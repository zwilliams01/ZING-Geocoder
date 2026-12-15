########################################################################################################
# 
# zing.py - validate, convert and geocode addresses to coordinates.
#
# Usage:  python zing.py                                       (opens the GUI window)
#         python zing.py <input.csv> [config.ini] [-o OUTPUT]   (command line)
#
#   -o / --output  where to write the results. A file name, or an existing folder
#                  (then <input>_geocoded.csv is written inside it).
#                  Default: <input>_geocoded.csv next to the input file.
#
# The window has file pickers and every config setting, and can load/save config files.
# It needs tkinter, which comes with Python on Windows and macOS.
#
# vvvvvvvvvvvvvvvvvvvvvvvvvvvvvvvvvvvvvvvvvv
# ALTER CONFIG WITH IDENTIFIER BEFORE USING!
# ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
#
# Input CSV may have:
#   - latitude/longitude columns (lat, latitude, y / lon, lng, long, longitude, x)
#   - an address column holding comma-separated address information
#     (address, addr, full_address, street_address, location)
#   - other columns will be carried over unchanged to the output file.
#   - completely empty rows (blank lines, or only commas) are skipped.
#
# Every row goes to the output file with these columns added:
#   lat_decimal, lon_decimal, lat_dms, lon_dms, county_fips, county_name, source,
#   status, review_reason, matched_address, address_used, match_type
#
# county_fips is the 5-digit state+county FIPS code (e.g. 39009 = Athens County, OH),
# the same as GEOID in Census TIGER county layers, for joining to county data. It is
# looked up from the final coordinates with the Census Bureau geocoder.
# Turn it off with county_codes = false in the [output] section of the config.
#
# Coordinate columns: decimal_degrees and dms in the [output] section (both on by
# default; at least one must be on) choose lat/lon_decimal and/or lat/lon_dms.
#
# Optional address part columns (address_parts in the [output] section, off by default):
#   addr_house_number, addr_street, addr_unit, addr_city, addr_state, addr_zip
#   address_parts = matched  -> parts of the address the geocoder matched
#   address_parts = used     -> parts of the address that was searched (address_used)
#
# status values:
#   OK        coordinates were fine, or the geocoder's first answer was fine
#   ACCEPTED  a result was accepted after a change (retry, fix or fallback);
#             see review_reason for what happened so it can be checked later
#   FAILED    could not be resolved; coordinates are left blank. fix manually
#
########################################################################################################

import argparse
import configparser
import csv
import json
import math
import os
import re
import queue
import subprocess
import sys
import threading
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request

try:                                  # only the window needs tkinter
    import tkinter as tk
    from tkinter import filedialog, messagebox, scrolledtext, ttk
except ImportError:
    tk = None

VERSION = "1.1"

# All messages go through say(). The command line prints them; the GUI shows them
# in its window (run() swaps in the GUI's function while it works).
_log = print


def say(message=""):
    _log(message)

# ---- Built-in defaults (used when the config file is missing or incomplete) ----
DEFAULT_CONFIG = "config_default.ini"
DEFAULT_REGION_NAME = "Ohio"
DEFAULT_BOX = {
    "min_lat": 38.4,
    "max_lat": 42.0,
    "min_lon": -84.9,
    "max_lon": -80.5,
}
# ZIP codes must start with one of these (set with zip_prefixes in the config file).
# Empty means no ZIP check. main() fills this in after the config is loaded.
ZIP_PREFIXES = ()

DEFAULT_GEOCODER = {
    "enabled": True,
    "base_url": "https://nominatim.openstreetmap.org/search",
    "user_agent": "zing/1.1 (you@example.edu)",   # placeholder: must be replaced
    "country_codes": "us",
    "delay_seconds": 1.1,
    "timeout_seconds": 15.0,
    "cache_file": "geocode_cache.json",
    "debug": False,
}

# [output] section
DEFAULT_OUTPUT = {
    "county_codes": True,        # add county_fips / county_name columns
    "address_parts": "off",      # off | matched | used
    "decimal_degrees": True,     # add lat_decimal / lon_decimal columns
    "dms": False,                 # add lat_dms / lon_dms columns
}
ADDRESS_PART_MODES = ("off", "matched", "used")

# Census Bureau geocoder: coordinates -> county (free, no key needed)
COUNTY_LOOKUP_URL = "https://geocoding.geo.census.gov/geocoder/geographies/coordinates"
COUNTY_LOOKUP_DELAY = 0.25       # seconds between Census requests

LAT_NAMES = ["lat", "latitude", "y"]
LON_NAMES = ["lon", "lng", "long", "longitude", "x"]
ADDRESS_NAMES = ["address", "addr", "full_address", "fulladdress",
                 "street_address", "location"]

# When a street address cannot be found, fall back to the center of its town
# (marked ACCEPTED, with the reason). Set to False to mark such rows FAILED instead.
USE_TOWN_FALLBACK = True

# State/county route addresses: 'State Route 7 North', 'SR 850', 'OH-7' ...
ROUTE_PATTERN = (r"\b(?:ohio\s+state\s+(?:route|rte|highway|hwy)\.?|"
                 r"state\s+route|state\s+rte\.?|state\s+(?:highway|hwy)\.?|"
                 r"ohio(?:\s+(?:route|rte|rt|highway|hwy|sr))?\.?|"
                 r"st\.?\s+rt[e]?\.?|s\.r\.|sr|oh|"
                 r"united\s+states\s+(?:highway|hwy|route|rte)|"
                 r"u\.\s?s\.?(?:\s+(?:highway|hwy|route|rte|rt)\.?)?|"
                 r"us(?:\s+(?:highway|hwy|route|rte|rt)\.?)?|"
                 r"county\s+(?:road|rd|rte|route|highway|hwy)\.?|co\.?\s+(?:road|rd|ro)\.?|c\.r\.|cr|"
                 r"township\s+(?:road|rd)\.?|twp\.?\s+(?:road|rd)\.?)"
                 r"[\s.-]*(\d{1,4}[A-Za-z]?)\b"
                 r"(?:\s+(?:north|south|east|west|n|s|e|w)\b\.?)?")

# Address text containing one of these (and not starting with a house number) is
# treated as a place description, so the town center is searched instead.
# Add your own phrases here, in lowercase.
PLACE_WORDS = ["downtown", "uptown", "business district", "historic district",
               "town square", "village square", "public square", "town center",
               "city center", "village center", "town centre", "city centre",
               "various locations", "several locations", "multiple locations",
               "locations throughout", "citywide", "city-wide", "townwide", "village-wide",
               "historic downtown", "historic uptown"]
# Words removed from a place description to leave just the town name
PLACE_FILLER = (r"\b(?:downtown|uptown|historic|business|district|area|town|city|village|"
                r"square|public|center|centre|of|the|various|several|multiple|locations?|"
                r"throughout|citywide|city-wide|townwide|village-wide)\b")

# A venue name followed by a street ('Pine Park Gallia Pike Road') gets a comma
# inserted after the venue, so the venue name can be searched on its own.
VENUE_WORDS = ["community center", "recreation center", "civic center", "senior center",
               "community building", "shelter house", "town hall", "city hall",
               "village hall", "fire station", "fairgrounds", "amphitheater",
               "amphitheatre", "playground", "courthouse", "stadium", "pavilion",
               "museum", "library", "gazebo", "church", "school", "plaza", "park", "field"]
VENUE_PATTERN = r"\b(?:" + "|".join(VENUE_WORDS) + r")\b"
STREET_PATTERN = (r"\b(?:road|rd|street|st|avenue|ave|pike|lane|ln|drive|dr|highway|hwy|"
                  r"route|rt|boulevard|blvd|court|ct|way|trail|trl|parkway|pkwy|circle|"
                  r"cir|place|pl)\b")

# Nominatim "addresstype" values that mean the match is a whole area, not a spot
COARSE_TYPES = {
    "city", "town", "village", "hamlet", "suburb", "neighbourhood", "quarter",
    "municipality", "county", "state", "postcode", "country", "region",
    "state_district", "city_district", "borough", "district", "province",
}
# What counts as a town when we ask for "the center of <town>"
TOWN_TYPES = {"city", "town", "village", "hamlet", "suburb", "municipality",
              "township", "borough", "city_district", "neighbourhood", "quarter"}
ROAD_TYPES = {"road", "highway", "street", "residential", "path", "footway"}

NEW_COLUMNS = ["lat_decimal", "lon_decimal", "lat_dms", "lon_dms",
               "county_fips", "county_name",
               "source", "status", "review_reason", "matched_address",
               "address_used", "match_type"]
COUNTY_COLUMNS = ["county_fips", "county_name"]
DD_COLUMNS = ["lat_decimal", "lon_decimal"]
DMS_COLUMNS = ["lat_dms", "lon_dms"]
ADDRESS_PART_COLUMNS = ["addr_house_number", "addr_street", "addr_unit",
                        "addr_city", "addr_state", "addr_zip"]


# ---- Config ---------------------------------------------------------------
def load_config(path):
    # Return the settings from an INI file (see config_from_parser).
    # A missing file just reads nothing, so every setting keeps its default.
    parser = configparser.ConfigParser(interpolation=None)
    parser.read(path, encoding="utf-8-sig")
    return config_from_parser(parser)


def config_from_parser(parser):
    # Return {'name', 'box', 'geocoder', 'zip_prefixes', 'output'} from a ConfigParser
    # (read from a file, or filled in by the GUI). Missing keys keep their defaults.
    # Raises ValueError if a value is unusable.
    name = DEFAULT_REGION_NAME
    box = dict(DEFAULT_BOX)
    geo = dict(DEFAULT_GEOCODER)
    zip_prefixes = ()

    if parser.has_section("region"):
        section = parser["region"]
        name = section.get("name", name).strip()
        prefixes = [p for p in re.split(r"[,\s]+", section.get("zip_prefixes", "")) if p]
        for prefix in prefixes:
            if not (prefix.isdigit() and 1 <= len(prefix) <= 5):
                raise ValueError(f"zip_prefixes must be digits like 43, 44, 45 (found '{prefix}')")
        zip_prefixes = tuple(prefixes)
        for key in box:
            if key in section:
                try:
                    box[key] = float(section[key])
                except ValueError:
                    raise ValueError(f"'{key}' must be a number, found '{section[key]}'")

    if not (-90 <= box["min_lat"] < box["max_lat"] <= 90):
        raise ValueError("min_lat must be less than max_lat, both between -90 and 90")
    if not (-180 <= box["min_lon"] < box["max_lon"] <= 180):
        raise ValueError("min_lon must be less than max_lon, both between -180 and 180")

    if parser.has_section("geocoder"):
        section = parser["geocoder"]
        try:
            geo["enabled"] = section.getboolean("enabled", geo["enabled"])
            geo["debug"] = section.getboolean("debug", geo["debug"])
            geo["delay_seconds"] = section.getfloat("delay_seconds", geo["delay_seconds"])
            geo["timeout_seconds"] = section.getfloat("timeout_seconds", geo["timeout_seconds"])
        except ValueError as err:
            raise ValueError(f"bad value in [geocoder]: {err}")
        for key in ("base_url", "user_agent", "country_codes", "cache_file"):
            if key in section:
                geo[key] = section[key].strip()

    # The public Nominatim server allows at most one request per second
    if geo["delay_seconds"] < 1.0:
        geo["delay_seconds"] = 1.0

    output = dict(DEFAULT_OUTPUT)
    if parser.has_section("output"):
        section = parser["output"]
        try:
            for key in ("county_codes", "decimal_degrees", "dms"):
                output[key] = section.getboolean(key, output[key])
        except ValueError as err:
            raise ValueError(f"bad value in [output]: {err}")
        mode = section.get("address_parts", output["address_parts"]).strip().lower()
        # Accept true/false too: true means the matched address
        mode = {"true": "matched", "yes": "matched", "on": "matched", "1": "matched",
                "false": "off", "no": "off", "0": "off", "none": "off", "": "off"}.get(mode, mode)
        if mode not in ADDRESS_PART_MODES:
            raise ValueError(f"address_parts must be off, matched or used (found '{mode}')")
        output["address_parts"] = mode
    if not (output["decimal_degrees"] or output["dms"]):
        raise ValueError("turn on decimal_degrees, dms or both, "
                         "or the output would have no coordinates")

    return {"name": name, "box": box, "geocoder": geo, "zip_prefixes": zip_prefixes,
            "output": output}


# ---- Parsing and conversion -----------------------------------------------
def parse_coordinate(text):
    #Turn '39.33' or a DMS string like 39 19 48 N into signed decimal degrees.
    #Raises ValueError if the text can't be understood.
    text = text.strip()
    if text == "":
        raise ValueError("empty value")

    # Plain decimal number (reject nan/inf, which float() happily accepts)
    try:
        value = float(text)
        if not math.isfinite(value):
            raise ValueError("not a finite number")
        return value
    except ValueError:
        pass

    # Degrees / minutes / seconds, e.g. 39°19'48"N or 39 19 48 N
    numbers = re.findall(r"\d+(?:\.\d+)?", text)
    if len(numbers) == 0 or len(numbers) > 3:
        raise ValueError("unreadable coordinate")

    parts = [float(n) for n in numbers]
    while len(parts) < 3:
        parts.append(0.0)
    degrees, minutes, seconds = parts
    if minutes >= 60 or seconds >= 60:
        raise ValueError("minutes/seconds out of range")

    value = degrees + minutes / 60 + seconds / 3600

    letters = re.findall(r"[NSEWnsew]", text)
    if text.startswith("-") or (letters and letters[-1].upper() in "SW"):
        value = -value
    return value


def decimal_to_dms(value, is_lat):
    #Format decimal degrees as 39°19'48.00"N.
    if is_lat:
        hemisphere = "N" if value >= 0 else "S"
    else:
        hemisphere = "E" if value >= 0 else "W"

    #Work in integer hundredths of a second to avoid 59.999 -> 60.00 errors
    hundredths = round(abs(value) * 3600 * 100)
    degrees = hundredths // 360000
    remainder = hundredths % 360000
    minutes = remainder // 6000
    seconds = (remainder % 6000) / 100
    return f"{degrees}°{minutes:02d}'{seconds:05.2f}\"{hemisphere}"


# ---- Coordinate checks and auto-fixes -------------------------------------
def is_valid(lat, lon):
    return -90 <= lat <= 90 and -180 <= lon <= 180


def in_box(lat, lon, box):
    return (box["min_lat"] <= lat <= box["max_lat"]
            and box["min_lon"] <= lon <= box["max_lon"])


def check_point(lat, lon, box, region_name):
    #Return a list of problem descriptions (empty list means the point is fine).
    if not is_valid(lat, lon):
        return ["outside valid range (lat +/-90, lon +/-180)"]
    if lat == 0 and lon == 0:
        return ["zero placeholder (0, 0)"]
    if not in_box(lat, lon, box):
        return [f"outside expected region ({region_name})"]
    return []


def suggest_fix(lat, lon, box):
    #If a simple mistake explains a bad point and the fixed point lands inside
    #the region, return (new_lat, new_lon, description). Otherwise None.
    if in_box(lon, lat, box):
        return lon, lat, "lat/lon were swapped, swapped back"
    if in_box(lat, -lon, box):
        return lat, -lon, "longitude was missing its minus sign, added it"
    return None


# ---- Address helpers ------------------------------------------------------
def normalize_address(text):
    #Collapse whitespace and tidy comma spacing in a one-line address.
    text = re.sub(r"\s+", " ", text.strip())
    text = re.sub(r"\s*,\s*", ", ", text)
    text = re.sub(r"(,\s*)+", ", ", text)
    return text.strip(" ,")


def simplify_address(address):
    #Drop apartment/unit/suite text, which often confuses geocoders.
    text = re.sub(r"[,\s]*\b(?:apt|apartment|unit|suite)\b\.?\s*#?\s*(?:\d[\w-]*|[A-Za-z]\b)",
                  "", address, flags=re.IGNORECASE)
    text = re.sub(r"[,\s]*#\s*[\w-]+", "", text)
    return normalize_address(text)


def house_number_of(address):
    #'940 Second Street, ...' -> '940' (else '').
    match = re.match(r"\s*(\d+[A-Za-z]?)(?:-\d+)?\s", address)
    return match.group(1).lower() if match else ""


def has_house_number(hit, address):
    #True if the match is the numbered building/address itself, not just the road
    #or an area with the street's name ('Second Street Historic District').
    number = house_number_of(address)
    if not number:
        return True
    details = hit.get("address") or {}
    if details.get("house_number"):
        return number in re.split(r"[;,\s-]+", str(details["house_number"]).lower())
    return any(p.strip().lower() == number for p in hit["display_name"].split(","))


def describe_precision(hit, address):
    #Return a warning if the match is less precise than the address implies.
    if has_house_number(hit, address):
        return ""
    kind = hit["addresstype"]
    if kind in ROAD_TYPES:
        return "matched to the street, house number not found"
    name = hit["display_name"].split(",")[0].strip()
    return (f"house number not found; matched the {kind or 'place'} '{name}', "
            "not the building")


# ---- Address cleanup ------------------------------------------------------
US_STATES = {
    "AL": "Alabama", "AK": "Alaska", "AZ": "Arizona", "AR": "Arkansas",
    "CA": "California", "CO": "Colorado", "CT": "Connecticut", "DE": "Delaware",
    "DC": "District of Columbia", "FL": "Florida", "GA": "Georgia", "HI": "Hawaii",
    "ID": "Idaho", "IL": "Illinois", "IN": "Indiana", "IA": "Iowa", "KS": "Kansas",
    "KY": "Kentucky", "LA": "Louisiana", "ME": "Maine", "MD": "Maryland",
    "MA": "Massachusetts", "MI": "Michigan", "MN": "Minnesota", "MS": "Mississippi",
    "MO": "Missouri", "MT": "Montana", "NE": "Nebraska", "NV": "Nevada",
    "NH": "New Hampshire", "NJ": "New Jersey", "NM": "New Mexico", "NY": "New York",
    "NC": "North Carolina", "ND": "North Dakota", "OH": "Ohio", "OK": "Oklahoma",
    "OR": "Oregon", "PA": "Pennsylvania", "RI": "Rhode Island", "SC": "South Carolina",
    "SD": "South Dakota", "TN": "Tennessee", "TX": "Texas", "UT": "Utah",
    "VT": "Vermont", "VA": "Virginia", "WA": "Washington", "WV": "West Virginia",
    "WI": "Wisconsin", "WY": "Wyoming",
}
STATE_BY_NAME = {name.lower(): abbr for abbr, name in US_STATES.items()}
COUNTRY_WORDS = {"united states", "united states of america", "usa", "us", "u.s.", "u.s.a."}


def zip_ok(zipcode):
    #True if the ZIP starts with one of the configured prefixes (or none are set).
    return not ZIP_PREFIXES or any(zipcode.startswith(p) for p in ZIP_PREFIXES)


def rejected_zips(address):
    #ZIP codes in the address (after the street part) that fail the prefix check.
    found = []
    for part in [p.strip() for p in address.split(",") if p.strip()][1:]:
        for match in re.finditer(r"\b\d{5}(?:-\d{4})?\b", part):
            zipcode = match.group(0)[:5]
            if not zip_ok(zipcode) and zipcode not in found:
                found.append(zipcode)
    return found


def split_after(tokens, end, parts):
    #Split tokens after index end-1 into street and town, or None if what follows
    #is not a town (nothing, a unit like 'Apt 4', or anything with digits).
    direction = tokens[end].rstrip(".").lower() if end < len(tokens) else ""
    # Only an abbreviation ('Main St NW Athens') belongs to the street. A full
    # word starts the town: 'Rd West Union', 'St North Canton', 'Rd South Point'.
    if direction in DIRECTION_WORDS or (direction in DIRECTION_ABBREVIATIONS
                                        and end == len(tokens) - 1):
        end += 1                                  # 'Main St NW', 'Oak Rd West'
    rest = " ".join(tokens[end:])
    if rest == "" or re.search(r"\d", rest) or re.match(
            r"(?:apt|apartment|unit|suite|ste|bldg|building|room|rm|floor|fl|lot)\b",
            rest, flags=re.IGNORECASE):
        return None
    return [" ".join(tokens[:end]), rest] + parts[1:]


def split_street_and_city(parts):
    #'400 S Elm Street Washington Court House' (no comma) -> two parts:
    #'400 S Elm Street' and 'Washington Court House'. A route number also ends the
    #street: '6418 OH-124 Hillsboro' -> '6418 OH-124', 'Hillsboro'. Left alone when
    #what follows looks like a unit ('Apt 4') or contains digits.
    if not parts:
        return parts
    tokens = parts[0].split()

    route = re.search(ROUTE_PATTERN, parts[0], flags=re.IGNORECASE)
    if route:
        end = len(parts[0][:route.end(1)].split())     # tokens up to the route number
        return split_after(tokens, end, parts) or parts

    if len(tokens) < 4 or not re.match(r"\d", tokens[0]):
        return parts
    for index in range(2, len(tokens) - 1):
        if re.fullmatch(STREET_PATTERN, tokens[index].rstrip("."), flags=re.IGNORECASE):
            return split_after(tokens, index + 1, parts) or parts
    return parts


def clean_address(address):
    #Rewrite a messy one-line address as 'street, city, ST 12345'.
    #Drops the country, merges repeated state names ('OH' + 'Ohio 45697') and
    #moves the ZIP code to the end, which is the order Nominatim expects.
    parts = [p.strip() for p in address.split(",") if p.strip()]
    parts = split_street_and_city(parts)
    kept = []
    state = ""
    zipcode = ""

    for index, part in enumerate(parts):
        # 'OH 43160 United States' -> 'OH 43160'
        part = re.sub(r"[\s,]*\b(?:united\s+states(?:\s+of\s+america)?|usa|u\.s\.a?\.?)\s*$",
                      "", part, flags=re.IGNORECASE).strip()
        if part == "" or part.lower() in COUNTRY_WORDS:
            continue
        # The first part is the street: a 5-digit number there is a house number
        # (e.g. '63910 US Highway 50'), never a ZIP code.
        match = (re.search(r"\b\d{5}(?:-\d{4})?\b", part) if index > 0 or len(parts) == 1
                 else None)
        if index == 0 and len(parts) == 1 and match and re.match(r"\s*\d{5}\s+\S", part):
            match = None                                      # '63910 US Highway 50' alone
        if match:
            candidate = match.group(0)[:5]             # drop any +4 part
            if zip_ok(candidate):                      # ignore ZIPs outside the region
                zipcode = zipcode or candidate
            part = (part[:match.start()] + part[match.end():]).strip()
            if part == "":
                continue
        if part.upper() in US_STATES:
            state = state or part.upper()
            continue
        if part.lower() in STATE_BY_NAME:
            state = state or STATE_BY_NAME[part.lower()]
            continue
        kept.append(part)

    tail = " ".join(piece for piece in (state, zipcode) if piece)
    if tail:
        kept.append(tail)
    return ", ".join(kept)


def drop_house_number(address):
    #'1365 Coon Hill Rd, Winchester, OH 45697' -> 'Coon Hill Rd, Winchester, OH 45697'
    return re.sub(r"^\s*\d+[A-Za-z]?(?:-\d+)?\s+", "", address, count=1)


# ---- Address parts (optional output columns) -------------------------------
UNIT_PATTERN = (r"[,\s]*((?:\b(?:apt|apartment|unit|suite|ste)\b\.?\s*#?\s*"
                r"(?:\d[\w-]*|[A-Za-z]\b))|#\s*[\w-]+)")
CITY_KEYS = ("city", "town", "village", "hamlet", "municipality", "township")


def empty_parts():
    return {column: "" for column in ADDRESS_PART_COLUMNS}


def split_house_number(street):
    #'1365 Coon Hill Rd' -> ('1365', 'Coon Hill Rd'); no number -> ('', street)
    match = re.match(r"^\s*(\d+[A-Za-z]?(?:-\d+)?)\s+(.+)$", street)
    if match:
        return match.group(1), match.group(2).strip()
    return "", street.strip()


def parts_from_used(address):
    #Split a cleaned address ('144 N Second St Apt 2, Zaleski, OH 45698') into
    #house number, street, unit, city, state and ZIP.
    parts = empty_parts()
    pieces = [p.strip() for p in address.split(",") if p.strip()]
    if not pieces:
        return parts

    tail = re.match(r"^(?:([A-Z]{2})\b)?\s*(\d{5})?$", pieces[-1])
    if tail and (tail.group(1) in US_STATES or (tail.group(1) is None and tail.group(2))):
        parts["addr_state"] = tail.group(1) or ""
        parts["addr_zip"] = tail.group(2) or ""
        pieces.pop()
    if not pieces:
        return parts

    if len(pieces) >= 2:
        city = pieces[-1]
        candidates = pieces[:-1]
        # 'Pine Park, Gallia Pike Road, ...': prefer the piece that looks like a street
        street = next((p for p in candidates if re.match(r"\s*\d", p)), None) or next(
            (p for p in candidates if re.search(STREET_PATTERN, p, re.IGNORECASE)
             or re.search(ROUTE_PATTERN, p, re.IGNORECASE)), candidates[0])
        middle = [p for p in candidates if p is not street]
    elif (re.match(r"\s*\d", pieces[0]) or re.search(STREET_PATTERN, pieces[0], re.IGNORECASE)
          or re.search(ROUTE_PATTERN, pieces[0], re.IGNORECASE)):
        street, city, middle = pieces[0], "", []
    else:
        street, city, middle = "", pieces[0], []       # e.g. 'Milford, OH'

    units = []
    for text in [street] + middle:
        units += [m.group(1).strip() for m in re.finditer(UNIT_PATTERN, text, re.IGNORECASE)]
    street = normalize_address(re.sub(UNIT_PATTERN, "", street, flags=re.IGNORECASE))

    parts["addr_house_number"], parts["addr_street"] = split_house_number(street)
    parts["addr_unit"] = "; ".join(units)
    parts["addr_city"] = city
    return parts


def parts_from_match(details):
    #Address parts from Nominatim's addressdetails ({'house_number', 'road', ...}).
    parts = empty_parts()
    if not details:
        return parts
    parts["addr_house_number"] = details.get("house_number", "")
    parts["addr_street"] = details.get("road", "")
    parts["addr_unit"] = details.get("unit", "")
    parts["addr_city"] = next((details[k] for k in CITY_KEYS if details.get(k)), "")
    iso = details.get("ISO3166-2-lvl4", "")             # 'US-OH'
    state = details.get("state", "")
    if iso.startswith("US-"):
        parts["addr_state"] = iso[3:]
    else:
        parts["addr_state"] = STATE_BY_NAME.get(state.lower(), state)
    zip_match = re.match(r"\d{5}", details.get("postcode", ""))
    parts["addr_zip"] = zip_match.group(0) if zip_match else ""
    return parts


# ---- User agent check ---------------------------------------------------------
PLACEHOLDER_AGENT = re.compile(r"example\.|you@|your?[._-]?(?:name|email)@|@school\.edu"
                               r"|user@|name@|email@", re.IGNORECASE)


def user_agent_problem(agent):
    #'' if the user agent identifies a real person or app, else what is wrong with it.
    #Nominatim blocks anonymous clients, so it needs a real email address or website.
    agent = (agent or "").strip()
    if agent == "":
        return "the user agent is empty"
    if PLACEHOLDER_AGENT.search(agent):
        return f"the user agent '{agent}' is still a placeholder"
    if not re.search(r"[\w.+-]+@[\w-]+\.[\w.-]+|https?://\S+|\b[\w-]+\.(?:com|org|edu|net|gov|io)\b",
                     agent):
        return f"the user agent '{agent}' has no email address or website in it"
    return ""


# ---- Cache shared by the geocoder and the county lookup --------------------
class JsonCache:
    #A dict saved to a JSON file. Saved every 25 new entries and at the end.

    def __init__(self, path):
        self.path = path
        self.data = {}
        self.unsaved = 0
        if os.path.exists(path):
            try:
                cachefile = open(path, mode="r", encoding="utf-8")
                data = json.load(cachefile)
                cachefile.close()
                if isinstance(data, dict):
                    self.data = data
            except (OSError, ValueError):
                say(f"Warning: could not read cache file '{path}', starting fresh.")

    def __contains__(self, key):
        return key in self.data

    def __getitem__(self, key):
        return self.data[key]

    def __setitem__(self, key, value):
        self.data[key] = value
        self.unsaved += 1
        if self.unsaved >= 25:
            self.save()

    def save(self):
        if self.unsaved == 0:
            return
        try:
            cachefile = open(self.path, mode="w", encoding="utf-8")
            json.dump(self.data, cachefile, ensure_ascii=False, indent=1)
            cachefile.close()
            self.unsaved = 0
        except OSError as err:
            say(f"Warning: could not save cache file ({err})")


# ---- County lookup (Census Bureau) -----------------------------------------
class CountyLookup:
    #Finds the county FIPS code for a point with the Census Bureau geocoder.
    #Results are cached by coordinates (rounded to about 1 m); it stops after
    #3 failed requests in a row so a dead service does not slow the whole run.

    def __init__(self, cache, user_agent, timeout):
        self.cache = cache
        self.user_agent = user_agent
        self.timeout = timeout
        self.available = True
        self.failures = 0
        self.last_request = 0.0
        self.network_lookups = 0

    def lookup(self, lat, lon):
        #Return {'fips': '39009', 'name': 'Athens County'}, {} when the point is in
        #no US county, or None when the lookup failed.
        key = f"county|{lat:.5f}|{lon:.5f}"
        if key in self.cache:
            return self.cache[key]
        if not self.available:
            return None

        wait = COUNTY_LOOKUP_DELAY - (time.time() - self.last_request)
        if wait > 0:
            time.sleep(wait)
        params = {"x": f"{lon:.6f}", "y": f"{lat:.6f}", "benchmark": "Public_AR_Current",
                  "vintage": "Current_Current", "format": "json"}
        url = COUNTY_LOOKUP_URL + "?" + urllib.parse.urlencode(params)
        request = urllib.request.Request(url, headers={"User-Agent": self.user_agent})
        self.last_request = time.time()
        try:
            response = urllib.request.urlopen(request, timeout=self.timeout)
            body = response.read().decode("utf-8")
            response.close()
            counties = json.loads(body)["result"]["geographies"].get("Counties", [])
            result = {}
            if counties:
                result = {"fips": str(counties[0]["GEOID"]).zfill(5),
                          "name": counties[0].get("NAME", "")}
        except (urllib.error.URLError, OSError, ValueError, KeyError, TypeError,
                IndexError, AttributeError) as err:
            self.failures += 1
            if self.failures >= 3:
                self.available = False
                say(f"\nCounty lookup unavailable: 3 failed requests in a row "
                      f"(last error: {err}). Remaining rows get no county code.")
            return None

        self.failures = 0
        self.network_lookups += 1
        self.cache[key] = result
        return result


# ---- Nominatim geocoder ---------------------------------------------------
class Geocoder:
    #Talks to Nominatim politely: identifying User-Agent, at most one request
    #per delay_seconds, a persistent cache, and it stops if it gets blocked.

    def __init__(self, settings, cache, want_details=False):
        self.base_url = settings["base_url"]
        self.user_agent = settings["user_agent"]
        self.country_codes = settings["country_codes"]
        self.delay = settings["delay_seconds"]
        self.timeout = settings["timeout_seconds"]
        self.debug = settings.get("debug", False)
        # want_details: the address parts of each match are needed, so cached
        # results saved before parts were stored are looked up again
        self.want_details = want_details

        self.cache = cache
        self.available = True
        self.unavailable_reason = ""
        self.failures = 0
        self.last_request = 0.0
        self.network_lookups = 0
        self.cache_hits = 0

    def _disable(self, reason):
        self.available = False
        self.unavailable_reason = f"geocoder unavailable: {reason}"
        say(f"\n{self.unavailable_reason}. Remaining addresses will be marked FAILED.")

    def _note_failure(self, text):
        self.failures += 1
        if self.failures >= 3:
            self._disable(f"3 failed requests in a row (last error: {text})")

    def _request(self, params):
        #Send one request. Returns the parsed JSON list, or None on failure.
        wait = self.delay - (time.time() - self.last_request)
        if wait > 0:
            time.sleep(wait)

        url = self.base_url + "?" + urllib.parse.urlencode(params)
        request = urllib.request.Request(
            url, headers={"User-Agent": self.user_agent, "Accept-Language": "en"})
        self.last_request = time.time()

        try:
            response = urllib.request.urlopen(request, timeout=self.timeout)
            body = response.read().decode("utf-8")
            response.close()
            data = json.loads(body)
            if not isinstance(data, list):
                raise ValueError("unexpected response format")
        except urllib.error.HTTPError as err:
            if err.code in (403, 429):
                self._disable(f"Nominatim refused the request (HTTP {err.code}); "
                              "you may be rate-limited or blocked")
            else:
                self._note_failure(f"HTTP {err.code}")
            return None
        except (urllib.error.URLError, OSError, ValueError) as err:
            self._note_failure(str(err))
            return None

        self.failures = 0
        self.network_lookups += 1
        if self.network_lookups % 10 == 0:
            say(f"  {self.network_lookups} live lookups done...")
        return data

    def search(self, query, bounded_box=None, places_only=False):
        #Same as _search, but prints each lookup when debug is on.
        #places_only=True returns only a town/village/city match, never a road or building.
        result = self._search(query, bounded_box, places_only)
        if self.debug:
            kind = "region box" if bounded_box is not None else "anywhere"
            if places_only:
                kind += ", towns only"
            found = result["display_name"] if result else "no result"
            say(f"      search ({kind}): {query!r} -> {found}")
        return result

    def _search(self, query, bounded_box=None, places_only=False):
        #Return {'lat', 'lon', 'display_name', 'addresstype'} or None.
        #With bounded_box, Nominatim only returns matches inside that box.
        if not self.available:
            return None

        params = {"q": query, "format": "jsonv2", "addressdetails": "1",
                  "limit": "5" if places_only else "1"}
        if self.country_codes:
            params["countrycodes"] = self.country_codes

        key = f"{self.country_codes}|{query.lower()}"
        if bounded_box is not None:
            #viewbox is left,top,right,bottom = min_lon,max_lat,max_lon,min_lat
            params["viewbox"] = (f"{bounded_box['min_lon']},{bounded_box['max_lat']},"
                                 f"{bounded_box['max_lon']},{bounded_box['min_lat']}")
            params["bounded"] = "1"
            key += "|bounded|" + params["viewbox"]
        if places_only:
            key += "|places"

        if key in self.cache:
            cached = self.cache[key]
            # Older cache entries have no address parts; look those up again if needed
            if not (self.want_details and cached is not None and "address" not in cached):
                self.cache_hits += 1
                return cached

        data = self._request(params)
        if data is None:
            return None            # a failed request is never cached

        if places_only:
            data = [d for d in data if isinstance(d, dict)
                    and (d.get("addresstype") or d.get("type") or "") in TOWN_TYPES]

        result = None
        if len(data) > 0:
            try:
                item = data[0]
                result = {
                    "lat": float(item["lat"]),
                    "lon": float(item["lon"]),
                    "display_name": item.get("display_name", ""),
                    "addresstype": item.get("addresstype") or item.get("type") or "",
                    "address": item.get("address") if isinstance(item.get("address"),
                                                                 dict) else {},
                }
            except (KeyError, ValueError, TypeError, AttributeError):
                result = None

        self.cache[key] = result
        return result


STREET_PLURALS = {"streets": "Street", "roads": "Road", "avenues": "Avenue",
                  "lanes": "Lane", "drives": "Drive", "pikes": "Pike", "ways": "Way"}


def state_of(address):
    #Return the 2-letter state at the end of a cleaned address, or ''.
    parts = [p.strip() for p in address.split(",") if p.strip()]
    if parts:
        match = re.match(r"^([A-Z]{2})(?: \d{5})?$", parts[-1])
        if match and match.group(1) in US_STATES:
            return match.group(1)
    return ""


def state_matches(hit, address):
    #False only when the address names a state and the match is clearly in another.
    abbr = state_of(address)
    if abbr == "":
        return True
    return US_STATES[abbr].lower() in hit["display_name"].lower()


def route_kind(prefix):
    #'US Highway ' -> 'us', 'County Road ' -> 'county', anything else -> 'state'.
    text = prefix.lower().strip()
    if text.startswith(("township", "twp")):
        return "township"
    if text.startswith(("u.", "us", "united")):
        return "us"
    if "county" in text or text.startswith(("co", "c.r", "cr")):
        return "county"
    return "state"


def route_variants(address):
    #Alternative spellings of a numbered road, direction word removed, e.g.
    #'SR 671' -> 'State Route 671', 'OH 671'; '63910 US Highway 50' -> '63910 US 50',
    #'63910 U.S. 50', 'US Route 50'; 'County Road 12' -> 'CR 12'.
    street_part, comma, remainder = address.partition(",")
    match = re.search(ROUTE_PATTERN, street_part, flags=re.IGNORECASE)
    if not match:
        return []
    number = match.group(1)
    kind = route_kind(street_part[match.start():match.start(1)])
    abbr = state_of(address)

    if kind == "us":
        names = [f"US {number}", f"U.S. {number}", f"US Route {number}",
                 f"U.S. Route {number}", f"US Highway {number}"]
    elif kind == "county":
        names = [f"County Road {number}", f"CR {number}", f"Co Rd {number}",
                 f"County Rd {number}", f"Co Road {number}", f"CR-{number}"]
    elif kind == "township":
        names = [f"Township Road {number}", f"TR {number}", f"Twp Rd {number}",
                 f"Township Rd {number}"]
    else:
        names = [f"State Route {number}", f"SR {number}"]
        if abbr:
            names.append(f"{abbr} {number}")
            names.append(f"{US_STATES[abbr]} State Route {number}")

    variants = []
    for name in names:
        text = (street_part[:match.start()] + name + street_part[match.end():]
                + comma + remainder)
        text = normalize_address(text)
        if text != address and text not in variants:
            variants.append(text)
    return variants


# ---- Spelling variants ('Second' <-> '2nd', 'N' <-> 'North', 'St' <-> 'Street') -----
ORDINAL_WORDS = {
    "first": 1, "second": 2, "third": 3, "fourth": 4, "fifth": 5, "sixth": 6,
    "seventh": 7, "eighth": 8, "ninth": 9, "tenth": 10, "eleventh": 11,
    "twelfth": 12, "thirteenth": 13, "fourteenth": 14, "fifteenth": 15,
    "sixteenth": 16, "seventeenth": 17, "eighteenth": 18, "nineteenth": 19,
    "twentieth": 20, "thirtieth": 30, "fortieth": 40, "fiftieth": 50,
}
ORDINAL_BY_NUMBER = {number: word for word, number in ORDINAL_WORDS.items()}
DIRECTION_WORDS = {"n": "North", "s": "South", "e": "East", "w": "West",
                   "ne": "Northeast", "nw": "Northwest", "se": "Southeast", "sw": "Southwest"}
TYPE_WORDS = {"st": "Street", "rd": "Road", "ave": "Avenue", "ln": "Lane", "dr": "Drive",
              "blvd": "Boulevard", "ct": "Court", "hwy": "Highway", "pkwy": "Parkway",
              "cir": "Circle", "pl": "Place", "trl": "Trail", "ter": "Terrace"}
DIRECTION_ABBREVIATIONS = {v.lower(): k.upper() for k, v in DIRECTION_WORDS.items()}
TYPE_ABBREVIATIONS = {v.lower(): k.capitalize() for k, v in TYPE_WORDS.items()}


def ordinal_suffix(number):
    if 10 <= number % 100 <= 20:
        return "th"
    return {1: "st", 2: "nd", 3: "rd"}.get(number % 10, "th")


def toggle_ordinals(street):
    #'N Second St' -> 'N 2nd St' and 'N 2nd St' -> 'N Second St'.
    def to_digits(match):
        number = ORDINAL_WORDS[match.group(0).lower()]
        return f"{number}{ordinal_suffix(number)}"

    def to_word(match):
        word = ORDINAL_BY_NUMBER.get(int(match.group(1)))
        return word.capitalize() if word else match.group(0)

    words = r"\b(?:" + "|".join(ORDINAL_WORDS) + r")\b"
    if re.search(words, street, flags=re.IGNORECASE):
        return re.sub(words, to_digits, street, flags=re.IGNORECASE)
    return re.sub(r"\b(\d{1,2})(?:st|nd|rd|th)\b", to_word, street, flags=re.IGNORECASE)


def toggle_abbreviations(street, expand):
    #Expand ('N'->'North', 'St'->'Street') or abbreviate them. A street type is only
    #changed when it is the last word, so 'St Marys Rd' is not touched.
    tokens = street.split()
    for index, token in enumerate(tokens):
        bare = token.rstrip(".").lower()
        is_last = index == len(tokens) - 1
        if index == 0:
            continue                                  # the house number or first word
        if expand:
            if bare in DIRECTION_WORDS:
                tokens[index] = DIRECTION_WORDS[bare]
            elif is_last and bare in TYPE_WORDS:
                tokens[index] = TYPE_WORDS[bare]
        else:
            if bare in DIRECTION_ABBREVIATIONS:
                tokens[index] = DIRECTION_ABBREVIATIONS[bare]
            elif is_last and bare in TYPE_ABBREVIATIONS:
                tokens[index] = TYPE_ABBREVIATIONS[bare]
    return " ".join(tokens)


def spelling_variants(address):
    #Other spellings of the street part, e.g. for '144 N Second St, Zaleski, OH':
    #'144 N 2nd St', '144 North 2nd Street', '144 North Second Street'.
    street, comma, rest = address.partition(",")
    street = street.strip()
    ordinals = toggle_ordinals(street)
    has_full = any(t.rstrip(".").lower() in DIRECTION_ABBREVIATIONS or
                   t.rstrip(".").lower() in TYPE_ABBREVIATIONS for t in street.split()[1:])
    expand = not has_full or street == toggle_abbreviations(street, expand=False)
    forms = []
    if ordinals != street:
        forms.append(ordinals)
        forms.append(toggle_abbreviations(ordinals, expand))
    forms.append(toggle_abbreviations(street, expand))

    result = []
    for form in forms:
        text = normalize_address(form + comma + rest)
        if text != address and text not in result:
            result.append(text)
    return result[:3]


def agrees(hit, address, county=""):
    #True if the match names the town, ZIP or county the data gave (or if the data
    #gave none of them, so there is nothing to compare).
    shown = hit["display_name"].lower()
    clues = []
    locality = locality_of(address)
    if "," in locality:
        clues.append(locality.split(",")[0].strip().lower())
        zip_match = re.search(r"\d{5}", locality)
        if zip_match:
            clues.append(zip_match.group(0))
    county_name = re.sub(r"\bcounty\b", "", county or "", flags=re.IGNORECASE).strip().lower()
    # A road-only match for an address with a house number only says "a road with this
    # name exists", and road names repeat within a county. Then the county alone is not
    # enough: the match must also name the town or ZIP from the data.
    road_only = (hit.get("addresstype") or "") in ROAD_TYPES
    has_house_number = re.match(r"\s*\d", address) is not None
    has_local_clue = any(clues)
    if county_name and not (road_only and has_house_number and has_local_clue):
        clues.append(county_name)
    clues = [c for c in clues if c]
    if not clues:
        return True
    if not any(clue in shown for clue in clues):
        return False

    # A different ZIP than the data's means a different town, even in the right county,
    # unless the town name itself matches (then the data's ZIP is probably the typo).
    data_zip = re.search(r"\b(\d{5})\b", locality)
    hit_zip = re.search(r"\b(\d{5})(?:-\d{4})?,\s*united states\s*$", shown)
    if data_zip and hit_zip and data_zip.group(1) != hit_zip.group(1):
        city = locality.split(",")[0].strip().lower() if "," in locality else ""
        if not (city and city in shown):
            return False
    return True


def same_town(hit, address):
    #True when the address is just a town ('Loveland, OH', no street) and the match
    #is a town with exactly that name in the same state.
    if hit.get("addresstype") not in TOWN_TYPES:
        return False
    pieces = [p.strip() for p in address.split(",") if p.strip()]
    if not pieces or re.match(r"\d", pieces[0]):
        return False
    if len(pieces) > 1 and not re.match(r"^[A-Z]{2}(?: \d{5})?$", pieces[-1]):
        return False                     # more than 'Town, ST': not a bare town query
    if len(pieces) > 2:
        return False
    town = pieces[0].lower()
    hit_name = hit["display_name"].split(",")[0].strip().lower()
    return hit_name == town and state_matches(hit, address)


def split_multiple(text):
    #'72 N Paint, 39 S Paint and 17 W 2nd' -> ('72 N Paint', ['39 S Paint', '17 W 2nd'])
    if re.match(r"\s*\d", text) is None:
        return text.strip(), []          # starts with a name, not a house number
    pieces = re.split(r"\s*(?:;|&|,|\band\b)\s*"
                      r"(?=\d{1,4}[A-Za-z]?\s+(?!(?:floor|fl|unit|suite|ste|apt|room|rm)\b)[A-Za-z])",
                      text, flags=re.IGNORECASE)
    return pieces[0].strip(), [p.strip() for p in pieces[1:]]


def suffix_variant(address):
    #'72 N Paint, Chillicothe, OH' -> ['72 N Paint Street, Chillicothe, OH'] when the
    #street has a house number but no 'Street/Road/...' word.
    parts = [p.strip() for p in address.split(",") if p.strip()]
    if not parts:
        return []
    first = parts[0]
    if (re.match(r"\d+[A-Za-z]?\s+\S", first)
            and not re.search(STREET_PATTERN, first, flags=re.IGNORECASE)
            and not re.search(ROUTE_PATTERN, first, flags=re.IGNORECASE)):
        return [", ".join([first + " Street"] + parts[1:])]
    return []


def locality_of(address):
    #Return 'City, OH 45601' from a cleaned address, or '' if it can't be found.
    parts = [p.strip() for p in address.split(",") if p.strip()]
    if len(parts) < 2:
        return ""
    if re.match(r"^[A-Z]{2}(?: \d{5}(?:-\d{4})?)?$", parts[-1]) and len(parts) >= 3:
        return f"{parts[-2]}, {parts[-1]}"
    return parts[-1]


def venue_in_text(first_part):
    #'The Pavilion in Yoctangee Park' -> 'Yoctangee Park' (else '').
    match = re.search(r"\b(?:in|at)\s+(.+)$", first_part, flags=re.IGNORECASE)
    if match and re.search(VENUE_PATTERN, match.group(1), flags=re.IGNORECASE):
        return match.group(1).strip()
    return ""


def intersection_streets(first_part):
    #'corner Main and Vine Streets' -> ['Main Street', 'Vine Street'] (else []).
    match = re.match(r"^\s*(?:the\s+)?(?:corner|intersection)\s+(?:of\s+)?(.+?)\s+"
                     r"(?:and|&|at)\s+(.+?)\s*$", first_part, flags=re.IGNORECASE)
    if not match:
        return []
    names = [match.group(1).strip(), match.group(2).strip()]
    suffix = ""
    for name in names:                       # shared ending, e.g. 'Vine Streets'
        last = name.split()[-1]
        if last.lower() in STREET_PLURALS:
            suffix = STREET_PLURALS[last.lower()]
        elif re.fullmatch(STREET_PATTERN, last, flags=re.IGNORECASE) and not suffix:
            suffix = last
    result = []
    for name in names:
        words = name.split()
        if words[-1].lower() in STREET_PLURALS:
            words[-1] = STREET_PLURALS[words[-1].lower()]
        elif not re.fullmatch(STREET_PATTERN, words[-1], flags=re.IGNORECASE) and suffix:
            words.append(suffix)
        result.append(" ".join(words))
    return result


def geocode_with_fallbacks(address, cfg, geocoder, county=""):
    #Try to geocode one address. Returns (hit, notes, failure_text).
    #notes are review remarks for results accepted after a change.
    #A match is only accepted if it names the town, ZIP or county from the data.
    if geocoder is None:
        return None, [], "address not geocoded (geocoding is disabled)"

    box = cfg["box"]
    region = cfg["name"]
    address = clean_address(address) or address
    if geocoder.debug:
        say(f"    geocoding: {address!r}")
    doubtful = []           # matches inside the box that are in the wrong place

    route_match = re.search(ROUTE_PATTERN, address.split(",")[0], flags=re.IGNORECASE)
    route_number = route_match.group(1) if route_match else ""

    def usable(hit, town=False):
        if hit is None:
            return False
        if (route_number and not town
                and not re.search(rf"(?<!\d){re.escape(route_number)}(?!\d)",
                                  hit["display_name"])):
            if geocoder.debug:
                say(f"      -> rejected: wrong road (route {route_number} is not "
                      "in the match)")
            doubtful.append(hit)
            return False
        if same_town(hit, address):
            # 'Loveland, OH' matched the city of Loveland: towns often cross county
            # lines, so the county is not required (process_row flags the difference)
            if geocoder.debug:
                say("      -> accepted (the town itself, by name)")
            return True
        if agrees(hit, address, county):
            if geocoder.debug:
                say("      -> accepted (matches the town, ZIP or county)")
            return True
        if geocoder.debug:
            say(f"      -> rejected: not the town/ZIP/county in the data "
                  f"(county in data: {county!r})")
        doubtful.append(hit)
        return False

    def finish(hit, notes):
        warning = describe_precision(hit, address)
        if warning:
            notes.append(warning)
        return hit, notes, ""

    def accept(hit, notes):
        #Like finish, but when an address with a house number matched only the road or
        #an area: try other spellings first, hoping for the exact building.
        if not has_house_number(hit, address):
            spellings = route_variants(address) if route_number else spelling_variants(address)
            for variant in spellings[:6]:
                better = geocoder.search(variant, bounded_box=box)
                if (better is not None and has_house_number(better, address)
                        and usable(better)):
                    return finish(better, notes + [f"matched the building as '{variant}'"])
        return finish(hit, notes)

    # 1. Plain search
    first = geocoder.search(address)
    if first is not None and in_box(first["lat"], first["lon"], box) and usable(first):
        return accept(first, [])

    if first is None:
        why = "no result for the address as written"
    else:
        shown = first["display_name"]
        if len(shown) > 60:
            shown = "..." + shown[-57:]
        if in_box(first["lat"], first["lon"], box):
            why = f"first result did not match the address ({shown})"
        else:
            why = (f"first result was outside {region} "
                   f"({first['lat']:.4f}, {first['lon']:.4f}: {shown})")

    # 2. Same address, but only accept matches inside the region box
    bounded = geocoder.search(address, bounded_box=box)
    if usable(bounded):
        return accept(bounded, [f"{why}; accepted a match found inside the {region} box"])

    # 3. Remove apartment/unit text and try again inside the region box
    simplified = simplify_address(address)
    if simplified != address:
        simple_hit = geocoder.search(simplified, bounded_box=box)
        if usable(simple_hit):
            return finish(simple_hit, [f"{why}; matched after removing unit text "
                                       f"('{simplified}')"])

    # 3a. The mailing city (e.g. 'Beaver') often differs from the place OpenStreetMap
    #     uses (e.g. 'Union Township, Pike County'): retry with the county or ZIP instead
    street_for_alt = address.split(",")[0].strip()
    if re.match(r"\d", street_for_alt):
        state_abbr = state_of(address)
        zip_match = re.search(r"\b(\d{5})\b", locality_of(address))
        county_name = re.sub(r"\bcounty\b", "", county or "", flags=re.IGNORECASE).strip()
        alternatives = []
        if zip_match:
            alternatives.append((f"{street_for_alt}, " + (f"{state_abbr} " if state_abbr else "")
                                 + zip_match.group(1), f"ZIP {zip_match.group(1)}"))
        if county_name:
            alternatives.append((f"{street_for_alt}, {county_name.title()} County"
                                 + (f", {state_abbr}" if state_abbr else ""),
                                 f"{county_name.title()} County"))
        for query, label in alternatives:
            if query == address:
                continue
            alt_hit = geocoder.search(query, bounded_box=box)
            if usable(alt_hit):
                return accept(alt_hit, [f"{why}; the town name did not match, so {label} "
                                        f"was used instead ('{query}')"])

    # 3b. Descriptions that Nominatim cannot search as written
    outside = first if (first is not None and not in_box(first["lat"], first["lon"], box)
                        and state_matches(first, address)) else None
    is_route = re.search(ROUTE_PATTERN, address.split(",")[0], flags=re.IGNORECASE) is not None
    if is_route:
        variants = route_variants(address)
    else:
        variants = suffix_variant(address)
        for spelling in spelling_variants(address):
            if spelling not in variants:
                variants.append(spelling)
    first_part = address.split(",")[0].strip()
    locality = locality_of(address)

    venue = venue_in_text(first_part)           # 'The Pavilion in Yoctangee Park'
    if venue:
        for query in (f"{venue}, {locality}" if locality else "", venue):
            if query == "":
                continue
            venue_hit = geocoder.search(query, bounded_box=box)
            if usable(venue_hit):
                return finish(venue_hit, [f"{why}; searched for the venue '{venue}' "
                                          f"instead of '{first_part}'"])

    corner = intersection_streets(first_part)  # 'corner Main and Vine Streets'
    for street in corner:
        query = f"{street}, {locality}" if locality else street
        street_hit = geocoder.search(query, bounded_box=box)
        if usable(street_hit):
            return finish(street_hit, [f"{why}; this is an intersection "
                                       f"('{first_part}'), so the point is on {street}, "
                                       "not the exact corner"])

    # 3c. Other spellings: state routes ('State Route 7 North' -> 'State Route 7', ...)
    #     or a missing street type ('72 N Paint' -> '72 N Paint Street')
    for variant in variants[:7]:
        variant_hit = geocoder.search(variant, bounded_box=box)
        if usable(variant_hit):
            return finish(variant_hit, [f"{why}; matched as '{variant}'"])

    # 4. Street address alone (city/ZIP from the data may disagree with OpenStreetMap)
    street_text = address.split(",")[0].strip()
    if is_route and street_text != address:
        # Numbered roads ('21 Township Rd 1087'): only inside the region box, since the
        # same route number exists in many counties. usable() still checks the number.
        for route_text in [street_text] + [v.split(",")[0].strip() for v in variants[:2]]:
            route_hit = geocoder.search(route_text, bounded_box=box)
            if usable(route_hit):
                return finish(route_hit, [f"{why}; matched using only the road "
                                          f"('{route_text}'), so the town was not used"])
    if street_text != "" and street_text != address and not is_route:
        street_note = (f"{why}; matched using only the first part of the address "
                       f"('{street_text}'), so the rest of it was not used")
        in_region = geocoder.search(street_text, bounded_box=box)
        if usable(in_region):
            return finish(in_region, [street_note])
        anywhere = geocoder.search(street_text)
        if anywhere is not None:
            if in_box(anywhere["lat"], anywhere["lon"], box):
                if usable(anywhere):
                    return finish(anywhere, [street_note])
            elif outside is None and state_matches(anywhere, address):
                outside = anywhere

    # 5. House number probably missing from OpenStreetMap: fall back to the street
    street_candidates = []
    for source in [address] + variants[:1]:
        stripped = drop_house_number(source)
        if stripped != source and stripped not in street_candidates:
            street_candidates.append(stripped)
    for street_only in street_candidates:
        street_hit = geocoder.search(street_only, bounded_box=box)
        if usable(street_hit):
            return street_hit, [f"{why}; house number not found, so this is a point on "
                                f"the street ('{street_only}'), not the building"], ""

    # 6. Street not found: use the center of the town instead
    if USE_TOWN_FALLBACK:
        town = re.sub(r"\s*\d{5}(?:-\d{4})?$", "", locality_of(address)).strip(" ,")
        if "," in town:
            town_hit = geocoder.search(town, bounded_box=box, places_only=True)
            if usable(town_hit, town=True):
                return finish(town_hit, [f"{why}; the street address was not found, "
                                         f"so this is the center of {town}"])

    # 7. Nothing inside the region: keep a same-state result, flagged for review
    if outside is not None:
        return finish(outside, [f"{why}; no match found inside the {region} box, "
                                "so these coordinates are outside the region"])

    if not geocoder.available:
        return None, [], geocoder.unavailable_reason
    if doubtful:
        other = doubtful[0]["display_name"]
        if len(other) > 70:
            other = "..." + other[-67:]
        return None, [], (f"geocoding failed: {why}; the only matches were in other "
                          f"places (e.g. {other}), so they were not used")
    return None, [], f"geocoding failed: {why}; no match inside {region}"


# ---- Per-row logic --------------------------------------------------------
def process_row(raw_lat, raw_lon, address, cfg, geocoder, county=""):
    #Decide the final coordinates and status for one row.
    box = cfg["box"]
    name = cfg["name"]
    out = {"lat": None, "lon": None, "source": "", "status": "FAILED",
           "reasons": [], "matched": "", "match_type": "", "details": {}}
    problems = []

    # Supplied coordinates come first
    if raw_lat != "" or raw_lon != "":
        try:
            lat = parse_coordinate(raw_lat)
            lon = parse_coordinate(raw_lon)
        except ValueError as err:
            problems.append(f"cannot read supplied coordinates ({err})")
        else:
            found = check_point(lat, lon, box, name)
            if not found:
                out.update(lat=lat, lon=lon, source="input", status="OK")
                return out

            fix = suggest_fix(lat, lon, box)
            if fix is not None:
                new_lat, new_lon, what = fix
                out.update(lat=new_lat, lon=new_lon,
                           source="input (auto-fixed)", status="ACCEPTED")
                out["reasons"].append(f"{what}; original was ({raw_lat}, {raw_lon})")
                return out
            problems.extend(found)

    # Otherwise (or if the coordinates were unusable) fall back to the address
    if address != "":
        hit, notes, failure = geocode_with_fallbacks(address, cfg, geocoder, county)
        if hit is not None:
            out.update(lat=hit["lat"], lon=hit["lon"], source="geocoded",
                       matched=hit["display_name"], match_type=hit["addresstype"],
                       details=hit.get("address") or {})
            for problem in problems:
                out["reasons"].append(f"supplied coordinates rejected ({problem}); "
                                      "used the address instead")
            out["reasons"].extend(notes)
            if county:
                warning = county_note(county, hit)
                if warning:
                    out["reasons"].append(warning)
            out["status"] = "ACCEPTED" if out["reasons"] else "OK"
            return out
        problems.append(failure)
    elif not problems:
        problems.append("no coordinates, and no usable address (empty or too vague)")

    out["reasons"] = problems
    return out


# ---- File handling --------------------------------------------------------
def find_column_containing(fieldnames, keywords, skip=()):
    #Return the first header containing any keyword (case-insensitive),
    #ignoring headers in 'skip'. Used for names like 'Event Location - City'.
    for name in fieldnames:
        if name in skip:
            continue
        lowered = name.strip().lower()
        for word in keywords:
            if word in lowered:
                return name
    return None


def clean_zip(text):
    #'45697', '45697.0' or '4569' (lost leading zero) -> a 5-digit string, or ''.
    text = re.sub(r"\.0+$", "", (text or "").strip())
    if text.isdigit() and 3 <= len(text) <= 5:
        return text.zfill(5)
    match = re.match(r"\d{5}(?:-\d{4})?$", text)
    return match.group(0) if match else ""


def venue_from_places(text):
    #'Downtown Jackson and Manpower Park' -> ('Manpower Park', 'Jackson'):
    #when a place description also names a venue (park, library, ...), the venue is the
    #better search. Returns ('', '') when there is no such venue.
    head = text.split(",")[0]
    segments = [s.strip() for s in re.split(r"\s*(?:\band\b|&|/|;)\s*", head,
                                            flags=re.IGNORECASE) if s.strip()]
    if len(segments) < 2:
        return "", ""
    venue = ""
    others = []
    for segment in segments:
        has_place_word = any(w in segment.lower() for w in PLACE_WORDS)
        if not venue and not has_place_word and re.search(VENUE_PATTERN, segment,
                                                          flags=re.IGNORECASE):
            venue = re.sub(r"^the\s+", "", segment, flags=re.IGNORECASE)
        else:
            others.append(segment)
    if not venue:
        return "", ""
    city = ""
    for segment in others:
        match = re.search(r"\b(?:in|throughout|around|near|beside)\s+(.+)$", segment,
                          flags=re.IGNORECASE)
        name = match.group(1) if match else segment
        name = re.sub(PLACE_FILLER, " ", name, flags=re.IGNORECASE)
        name = re.sub(r"\s+", " ", name).strip()
        if name:
            city = name
            break
    return venue, city


def looks_like_place(text):
    #True for descriptions like 'Downtown Gallipolis' (no house number).
    lowered = text.lower()
    return re.match(r"\s*\d", text) is None and any(w in lowered for w in PLACE_WORDS)


def split_venue(text):
    #'Pine Park Gallia Pike Road' -> 'Pine Park, Gallia Pike Road' (else unchanged).
    for match in re.finditer(VENUE_PATTERN, text, flags=re.IGNORECASE):
        venue = text[:match.end()].strip()
        rest = text[match.end():].strip()
        if (len(venue.split()) >= 2 and len(rest.split()) >= 2
                and re.search(STREET_PATTERN, rest, flags=re.IGNORECASE)):
            return venue + ", " + rest
    return text


PLACE_WORD_PATTERN = (r"\b(?:" + "|".join(re.escape(w) for w in
                      sorted(PLACE_WORDS, key=len, reverse=True)) + r")\b")


def place_piece(text):
    #Index of the comma piece holding the place word ('... ends downtown Lynchburg').
    pieces = [p.strip() for p in text.split(",") if p.strip()]
    for index, piece in enumerate(pieces):
        if re.search(PLACE_WORD_PATTERN, piece, flags=re.IGNORECASE):
            return index
    return 0


def tidy_town(name):
    name = re.sub(PLACE_FILLER, " ", name, flags=re.IGNORECASE)
    return re.sub(r"\s+", " ", name).strip(" .;:-")


def town_from_place(piece):
    #'ends downtown Lynchburg' -> 'Lynchburg'; 'Milford Business District' -> 'Milford';
    #'Various locations throughout Chillicothe' -> 'Chillicothe'.
    match = re.search(PLACE_WORD_PATTERN, piece, flags=re.IGNORECASE)
    if match is None:
        return tidy_town(piece)
    # 1. The words right after the place word, up to a connecting word
    after = re.split(r"\s+(?:in|at|near|on|by|beside|and|around|throughout|from|to)\s+|"
                     r"\s*[&;(/]\s*", " " + piece[match.end():] + " ",
                     flags=re.IGNORECASE)
    name = tidy_town(next((a for a in after if a.strip()), "")) if after else ""
    if name and after[0].strip():
        return name
    # 2. 'in/throughout/around/near <Town>'
    near = re.search(r"\b(?:in|throughout|around|near)\s+(.+)$", piece, flags=re.IGNORECASE)
    if near:
        name = tidy_town(near.group(1))
        if name:
            return name
    # 3. The words before the place word ('Milford Business District')
    return tidy_town(piece[:match.start()].split(" on ")[-1])


def place_to_city_query(text, city, state):
    #'Downtown Milford Business District in Milford, OH' -> 'Milford, OH'.
    #'North on SR 134, ... ends downtown Lynchburg, OH' -> 'Lynchburg, OH'.
    pieces = [p.strip() for p in text.split(",") if p.strip()]
    index = place_piece(text)
    rest = pieces[index + 1:]
    if city:
        name = city
    else:
        name = town_from_place(pieces[index])
        if name == "":
            return ""          # e.g. 'Several locations' with no town named
    if state:
        rest.append(state)
    return clean_address(", ".join([name] + rest))


ROUTE_WORDS = {"route", "rte", "rt", "sr", "us", "hwy", "highway", "cr", "tr", "road", "rd",
               "county", "township", "twp", "oh", "i", "interstate", "no", "number", "#"}


def embedded_address(text):
    #'Brick on 4th Street beside 47 S. Paint St. Chillicothe, OH' ->
    #'47 S. Paint St. Chillicothe, OH': a description that contains a house number
    #followed by a street. Returns '' when there is none. A number right after a
    #route word ('State Route 32') is a road number, not a house number.
    head, comma, rest = text.partition(",")
    tokens = head.split()
    for index in range(1, len(tokens) - 1):
        if not re.fullmatch(r"\d{1,6}[A-Za-z]?(?:-\d+)?", tokens[index]):
            continue
        if tokens[index - 1].rstrip(".:").lower() in ROUTE_WORDS:
            continue
        if re.fullmatch(r"(?:miles?|mi|blocks?|feet|ft|yards?|yds?|km|minutes?|mins?|"
                        r"hours?|hrs?|acres?|people|pm|am|p\.m|a\.m)\.?",
                        tokens[index + 1], flags=re.IGNORECASE):
            continue                                   # '2 miles north on SR 93'
        street = " ".join(tokens[index:])
        if (re.match(r"\d+[A-Za-z]?(?:-\d+)?\s+[A-Za-z]", street)
                and (re.search(STREET_PATTERN, street, flags=re.IGNORECASE)
                     or re.search(ROUTE_PATTERN, street, flags=re.IGNORECASE))):
            return street + comma + rest
    return ""


def build_address(row, addr_col, city_col, state_col, zip_col):
    #Combine the street text with separate city/state/ZIP columns when they exist.
    #A full one-line address in the address column is kept as is: the city is only
    #added when it is not already in the text (clean_address merges state and ZIP).
    raw = (row.get(addr_col) or "").strip() if addr_col else ""
    if raw and re.match(r"\d", raw):
        # '21 Township Road 1087 - Proctorville': a spaced dash, line break or tab
        # separates the street from the town. ('123-125 Main St' has no spaces.)
        raw = re.sub(r"\s*[\r\n\t]+\s*|\s+[-–—]\s+", ", ", raw)
    elif raw and embedded_address(normalize_address(raw)):
        # A description holding a real street address: search the address part
        raw = embedded_address(normalize_address(raw))
    elif raw:
        # Venue and street separated by a line break, tab, double space or dash:
        # turn the separator into a comma. Otherwise look for 'Venue Park Some Road'.
        spaced = re.sub(r"\s*[\r\n\t]+\s*|\s{2,}|\s+[-\u2013\u2014]\s+", ", ", raw)
        raw = spaced if spaced != raw else split_venue(normalize_address(raw))
    street = normalize_address(raw)
    if street == "":
        return ""

    street, _extra_addresses = split_multiple(street)   # several addresses in one cell

    if looks_like_place(street):
        place_city = normalize_address(row.get(city_col) or "") if city_col else ""
        place_state = normalize_address(row.get(state_col) or "") if state_col else ""
        venue, venue_city = venue_from_places(street)
        if venue:                       # 'Downtown Jackson and Manpower Park'
            rest_parts = [p.strip() for p in street.split(",")[1:] if p.strip()]
            pieces = [venue]
            town = place_city or venue_city
            if town and not any(town.lower() in p.lower() for p in rest_parts):
                pieces.append(town)
            pieces += rest_parts
            if place_state:
                pieces.append(place_state)
            return ", ".join(pieces)
        return place_to_city_query(street, place_city, place_state)

    pieces = [street]
    city = normalize_address(row.get(city_col) or "") if city_col else ""
    if city and city.lower() not in street.lower():
        pieces.append(city)
    state = normalize_address(row.get(state_col) or "") if state_col else ""
    if state:
        pieces.append(state)
    zipcode = clean_zip(row.get(zip_col) or "") if zip_col else ""
    if zipcode:
        pieces.append(zipcode)
    return ", ".join(pieces)


def county_note(county, hit):
    #Return a warning if the match's county differs from the county in the data.
    wanted = re.sub(r"\bcounty\b", "", county, flags=re.IGNORECASE).strip().lower()
    shown = hit["display_name"].lower()
    if wanted == "" or "county" not in shown:
        return ""                      # nothing to compare, or the match names no county
    if wanted in shown:
        return ""
    return f"match is not in {wanted.title()} County (matched: {hit['display_name']})"


def find_column(fieldnames, candidates):
    #Return the real header name matching any candidate (case-insensitive).
    for name in fieldnames:
        if name.strip().lower() in candidates:
            return name
    return None


def open_csv(path):
    #Open a CSV for reading, trying common encodings. Returns (file, encoding).
    #Raises FileNotFoundError if the file is missing.
    for encoding in ("utf-8-sig", "cp1252", "latin-1"):
        infile = open(path, mode="r", encoding=encoding, newline="")
        try:
            infile.read()          # force a full decode to find bad bytes now
            infile.seek(0)
            return infile, encoding
        except UnicodeDecodeError:
            infile.close()
    raise ValueError("could not decode the file with any supported encoding")


def is_empty_row(row):
    #True when every cell is blank (a blank line, or a line of only commas/spaces).
    for value in row.values():
        if isinstance(value, list):                  # extra cells beyond the header
            if any((v or "").strip() for v in value):
                return False
        elif (value or "").strip():
            return False
    return True


def choose_output_path(input_path, requested):
    #Default: <input>_geocoded.csv next to the input. A folder: that name inside it.
    default_name = os.path.splitext(os.path.basename(input_path))[0] + "_geocoded.csv"
    if not requested:
        return os.path.splitext(input_path)[0] + "_geocoded.csv"
    if os.path.isdir(requested) or requested.endswith(("/", "\\")):
        return os.path.join(requested, default_name)
    if not requested.lower().endswith(".csv"):
        requested += ".csv"                          # 'fall2' -> 'fall2.csv'
    return requested


def parse_arguments():
    parser = argparse.ArgumentParser(
        prog="zing.py",
        description="Validate, convert and geocode addresses to coordinates.")
    parser.add_argument("input", help="input CSV file")
    parser.add_argument("config", nargs="?", default=None,
                        help=f"config file (default: {DEFAULT_CONFIG})")
    parser.add_argument("-o", "--output",
                        help="output CSV file, or an existing folder to write it in "
                             "(default: <input>_geocoded.csv next to the input)")
    return parser.parse_args()


def main():
    args = parse_arguments()
    say(f"ZING version {VERSION}")

    # Config file: explicit argument, or the default config in the current folder
    if args.config is not None:
        config_path = args.config
        if not os.path.exists(config_path):
            say(f"Error: could not find the config file '{config_path}'")
            return
    else:
        config_path = DEFAULT_CONFIG

    try:
        cfg = load_config(config_path)
    except ValueError as err:
        say(f"Error in config file '{config_path}': {err}")
        return

    if os.path.exists(config_path):
        say(f"Using region '{cfg['name']}' from {config_path}")
    else:
        say(f"No config file found, using built-in defaults ({cfg['name']}).")

    run(args.input, cfg, args.output)


def run(input_path, cfg, output=None, log=None, progress=None, stop_event=None):
    #Process one CSV with the settings in cfg (from load_config/config_from_parser).
    #output: file or folder name (None = <input>_geocoded.csv).
    #log(message): where messages go (default: print).
    #progress(done, total): called after each row.
    #stop_event: a threading.Event; when set, the run stops after the current row.
    #Returns the output path, or None if the run could not start.
    global _log
    previous = _log
    if log is not None:
        _log = log
    try:
        return _run(input_path, cfg, output, progress, stop_event)
    finally:
        _log = previous


def _run(input_path, cfg, output, progress, stop_event):
    global ZIP_PREFIXES
    ZIP_PREFIXES = cfg["zip_prefixes"]
    want_county = cfg["output"]["county_codes"]
    parts_mode = cfg["output"]["address_parts"]
    if cfg["zip_prefixes"]:
        say(f"Region '{cfg['name']}', ZIPs starting {', '.join(cfg['zip_prefixes'])}")

    output_path = choose_output_path(input_path, output)
    out_dir = os.path.dirname(os.path.abspath(output_path))
    if not os.path.isdir(out_dir):
        say(f"Error: the output folder '{out_dir}' does not exist.")
        return
    if os.path.exists(output_path) and os.path.exists(input_path) \
            and os.path.samefile(output_path, input_path):
        say("Error: the output file is the input file; choose a different output file.")
        return

    try:
        infile, encoding = open_csv(input_path)
    except FileNotFoundError:
        say(f"Error: could not find the file '{input_path}'")
        return
    except ValueError as err:
        say(f"Error: {err}")
        return
    if encoding != "utf-8-sig":
        say(f"Note: '{input_path}' is not UTF-8; read it as {encoding}.")

    reader = csv.DictReader(infile)
    if reader.fieldnames is None:
        say("Error: the file is empty.")
        infile.close()
        return

    lat_col = find_column(reader.fieldnames, LAT_NAMES)
    lon_col = find_column(reader.fieldnames, LON_NAMES)
    addr_col = find_column(reader.fieldnames, ADDRESS_NAMES)
    has_coord_cols = lat_col is not None and lon_col is not None

    used = {c for c in (lat_col, lon_col, addr_col) if c}
    city_col = find_column_containing(reader.fieldnames, ["city", "town"], used)
    used.add(city_col)
    state_col = find_column_containing(reader.fieldnames, ["state"], used)
    used.add(state_col)
    zip_col = find_column_containing(reader.fieldnames, ["zip", "postal"], used)
    used.add(zip_col)
    county_col = find_column_containing(reader.fieldnames, ["county"], used)
    if addr_col is not None:
        found = [f"{label}: '{col}'" for label, col in
                 (("city", city_col), ("state", state_col), ("zip", zip_col),
                  ("county", county_col)) if col]
        say(f"Address column: '{addr_col}'" +
              (f"; also using {', '.join(found)}" if found else ""))

    if not has_coord_cols and addr_col is None:
        say("Error: need latitude/longitude columns and/or an address column.")
        say(f"Columns found: {', '.join(reader.fieldnames)}")
        infile.close()
        return

    # One cache file for Nominatim answers and county lookups
    cache = JsonCache(cfg["geocoder"]["cache_file"])

    # Geocoder (only needed when there is an address column)
    geocoder = None
    if addr_col is not None and cfg["geocoder"]["enabled"]:
        problem = user_agent_problem(cfg["geocoder"]["user_agent"])
        if problem:
            say(f"Error: {problem}.")
            say("Set 'user_agent' in the [geocoder] section (or the window) to your app")
            say("name and your own email, like zing/1.1 (yourname@ohio.edu) with your real address")
            say("Nominatim blocks anonymous or generic clients.")
            infile.close()
            return
        geocoder = Geocoder(cfg["geocoder"], cache, want_details=(parts_mode == "matched"))
        say(f"Geocoding with Nominatim ({cfg['geocoder']['base_url']}), "
              f"about 1 request per {cfg['geocoder']['delay_seconds']:g}s. "
              "Cached results are reused.")

    counties = None
    if want_county:
        counties = CountyLookup(cache, cfg["geocoder"]["user_agent"],
                                cfg["geocoder"]["timeout_seconds"])
        say("County FIPS codes from the Census Bureau geocoder.")
    if parts_mode != "off":
        say(f"Address part columns: from the {parts_mode} address.")

    skip = ((COUNTY_COLUMNS if not want_county else [])
            + (DD_COLUMNS if not cfg["output"]["decimal_degrees"] else [])
            + (DMS_COLUMNS if not cfg["output"]["dms"] else []))
    new_columns = [c for c in NEW_COLUMNS if c not in skip]
    if parts_mode != "off":
        new_columns += ADDRESS_PART_COLUMNS
    output_fields = list(reader.fieldnames) + [c for c in new_columns
                                               if c not in reader.fieldnames]
    try:
        outfile = open(output_path, mode="w", encoding="utf-8-sig", newline="")
    except PermissionError:
        say(f"Error: cannot write '{output_path}'. If it is open in Excel, close it and run again.")
        infile.close()
        return
    writer = csv.DictWriter(outfile, fieldnames=output_fields, extrasaction="ignore")
    writer.writeheader()

    counts = {"OK": 0, "ACCEPTED": 0, "FAILED": 0}
    geocoded = 0
    total = 0
    skipped = 0
    no_county = 0

    rows = list(reader)
    to_do = sum(1 for row in rows if not is_empty_row(row))
    cancelled = False

    try:
        for row in rows:
            if is_empty_row(row):
                skipped += 1
                continue
            if stop_event is not None and stop_event.is_set():
                cancelled = True
                break
            total += 1

            raw_lat = (row.get(lat_col) or "").strip() if has_coord_cols else ""
            raw_lon = (row.get(lon_col) or "").strip() if has_coord_cols else ""
            address = build_address(row, addr_col, city_col, state_col, zip_col)
            county = (row.get(county_col) or "").strip() if county_col else ""

            result = process_row(raw_lat, raw_lon, address, cfg, geocoder, county)

            ignored = rejected_zips(address) if address else []
            if ignored and result["lat"] is not None:
                result["reasons"].append(
                    f"ZIP {', '.join(ignored)} is outside this region's ZIP range, "
                    "so it was ignored")
                if result["status"] == "OK":
                    result["status"] = "ACCEPTED"

            if addr_col and result["lat"] is not None:
                cell = normalize_address(row.get(addr_col) or "")
                venue_name = venue_from_places(cell)[0] if looks_like_place(cell) else ""
                if venue_name:
                    result["reasons"].append(
                        f"cell names several places; searched for the venue '{venue_name}'")
                    if result["status"] == "OK":
                        result["status"] = "ACCEPTED"

            if addr_col and result["lat"] is not None:
                cell = normalize_address(row.get(addr_col) or "")
                if looks_like_place(cell) and place_piece(cell) > 0 and address:
                    result["reasons"].append(
                        f"cell is a description (e.g. a route); only "
                        f"'{address.split(',')[0]}' was used, so this is the town center")
                    if result["status"] == "OK":
                        result["status"] = "ACCEPTED"
                inner = embedded_address(cell) if not re.match(r"\d", cell) else ""
                if inner:
                    result["reasons"].append(
                        f"cell is a description; searched only the address in it "
                        f"('{inner.split(',')[0]}')")
                    if result["status"] == "OK":
                        result["status"] = "ACCEPTED"

            if addr_col and result["lat"] is not None:
                extras = split_multiple(normalize_address(row.get(addr_col) or ""))[1]
                if extras:
                    result["reasons"].append(
                        f"cell lists {len(extras) + 1} addresses; only the first was used")
                    if result["status"] == "OK":
                        result["status"] = "ACCEPTED"

            # County code for the final point. A failed lookup leaves the code blank
            # and says so in review_reason, but does not change the status.
            county_info = {}
            if counties is not None and result["lat"] is not None:
                county_info = counties.lookup(result["lat"], result["lon"])
                if county_info is None:
                    county_info = {}
                    result["reasons"].append("county code lookup failed; county_fips is blank")
                elif not county_info:
                    result["reasons"].append("point is not inside a US county; "
                                             "county_fips is blank")
                if not county_info:
                    no_county += 1

            out_row = dict(row)
            for column in new_columns:
                out_row[column] = ""

            used_address = clean_address(address) if address else ""
            if result["lat"] is not None and cfg["output"]["decimal_degrees"]:
                out_row["lat_decimal"] = f"{result['lat']:.6f}"
                out_row["lon_decimal"] = f"{result['lon']:.6f}"
            if result["lat"] is not None and cfg["output"]["dms"]:
                out_row["lat_dms"] = decimal_to_dms(result["lat"], True)
                out_row["lon_dms"] = decimal_to_dms(result["lon"], False)
            if want_county:
                out_row["county_fips"] = county_info.get("fips", "")
                out_row["county_name"] = county_info.get("name", "")
            out_row["source"] = result["source"]
            out_row["status"] = result["status"]
            out_row["review_reason"] = "; ".join(result["reasons"])
            out_row["matched_address"] = result["matched"]
            out_row["address_used"] = used_address
            out_row["match_type"] = result["match_type"]
            if parts_mode == "matched":
                out_row.update(parts_from_match(result["details"]))
            elif parts_mode == "used" and used_address:
                out_row.update(parts_from_used(used_address))

            counts[result["status"]] += 1
            if result["source"] == "geocoded":
                geocoded += 1
            writer.writerow(out_row)
            if progress is not None:
                progress(total, to_do)
    finally:
        infile.close()
        outfile.close()
        cache.save()

    if cancelled:
        say(f"\nCancelled: {to_do - total} rows were not processed; the output has "
            "only the rows done so far.")
    say(f"\nChecked {total} rows: {counts['OK']} OK, "
          f"{counts['ACCEPTED']} ACCEPTED (see review_reason), "
          f"{counts['FAILED']} FAILED (unresolved).")
    if skipped:
        say(f"Skipped {skipped} empty row{'s' if skipped != 1 else ''}.")
    if geocoder is not None:
        say(f"Geocoded {geocoded} addresses "
              f"({geocoder.network_lookups} live lookups, "
              f"{geocoder.cache_hits} answered from the cache).")
    if counties is not None and no_county:
        say(f"{no_county} located row{'s have' if no_county != 1 else ' has'} "
              "no county code (see review_reason).")
    say(f"Results: {output_path}")
    return output_path





########################################################################################################
# GUI: 'python zing.py' with no arguments opens this window
########################################################################################################

HERE = os.path.dirname(os.path.abspath(__file__))
SETTINGS_FILE = os.path.join(HERE, "zing_gui_settings.json")   # remembers the last config

# Every config setting: (section, key) -> (label next to it, kind, entry width).
# section/key is where it is saved in the .ini. kind is 'text', 'bool' (checkbox) or a
# tuple of choices (radio buttons).
FIELDS = {
    ("region", "name"): ("", "text", 24),
    ("region", "min_lat"): ("min", "text", 12),
    ("region", "max_lat"): ("max", "text", 12),
    ("region", "min_lon"): ("min", "text", 12),
    ("region", "max_lon"): ("max", "text", 12),
    ("region", "zip_prefixes"): ("", "text", 24),
    ("geocoder", "enabled"): ("Geocode addresses", "bool", 0),
    ("geocoder", "user_agent"): ("", "text", 46),
    ("geocoder", "base_url"): ("", "text", 46),
    ("geocoder", "country_codes"): ("", "text", 8),
    ("geocoder", "delay_seconds"): ("delay", "text", 6),
    ("geocoder", "timeout_seconds"): ("timeout", "text", 6),
    ("geocoder", "cache_file"): ("", "text", 30),
    ("geocoder", "debug"): ("Show every action in the messages", "bool", 0),
    ("output", "decimal_degrees"): ("Decimal degrees", "bool", 0),
    ("output", "dms"): ("DMS", "bool", 0),
    ("output", "county_codes"): ("County FIPS codes", "bool", 0),
    ("output", "address_parts"): ("", tuple(ADDRESS_PART_MODES), 0),
}
# How the window shows them: boxes from top to bottom, each a list of rows
# (row label, fields on that row, hint shown after them).
LAYOUT = [
    ("Region", [
        ("Region name", [("region", "name")], "shown in messages and review reasons"),
        ("Latitude", [("region", "min_lat"), ("region", "max_lat")],
         "south and north edges of the region box"),
        ("Longitude", [("region", "min_lon"), ("region", "max_lon")],
         "west and east edges (negative in the US)"),
    ]),
    ("Geocoder", [
        ("", [("geocoder", "enabled")], "off: only check coordinates"),
        ("User agent", [("geocoder", "user_agent")],
         "REQUIRED: app name + YOUR email, e.g. zing/1.1 (yourname@ohio.edu)"),
        ("Nominatim URL", [("geocoder", "base_url")], ""),
        ("Country codes", [("geocoder", "country_codes")], "e.g. us (blank = any country)"),
        ("Seconds", [("geocoder", "delay_seconds"), ("geocoder", "timeout_seconds")],
         "public Nominatim needs a delay of at least 1"),
        ("Cache file", [("geocoder", "cache_file")], "saved answers, kept in zing's folder"),
    ]),
    ("Options", [
        ("ZIP prefixes", [("region", "zip_prefixes")],
         "e.g. 43, 44, 45: other ZIPs are ignored (blank = no check)"),
        ("Coordinates", [("output", "decimal_degrees"), ("output", "dms")],
         "columns to write (at least one)"),
        ("County", [("output", "county_codes")], "county_fips (= TIGER GEOID) and county_name"),
        ("Address parts", [("output", "address_parts")],
         "matched = geocoder's address, used = searched address"),
        ("Debug", [("geocoder", "debug")], ""),
    ]),
]
SECTIONS = [("region", "Region"), ("geocoder", "Geocoder"), ("output", "Output")]  # in the .ini


# ---- Settings <-> config (no window needed, so these can be tested on their own) -----
def values_from_cfg(cfg):
    #Turn zing's settings dict into {(section, key): value} for the form.
    geo = cfg["geocoder"]
    values = {
        ("region", "name"): cfg["name"],
        ("region", "zip_prefixes"): ", ".join(cfg["zip_prefixes"]),
        ("output", "county_codes"): cfg["output"]["county_codes"],
        ("output", "address_parts"): cfg["output"]["address_parts"],
        ("output", "decimal_degrees"): cfg["output"]["decimal_degrees"],
        ("output", "dms"): cfg["output"]["dms"],
    }
    for key, number in cfg["box"].items():
        values[("region", key)] = repr(number)
    for key in ("enabled", "debug"):
        values[("geocoder", key)] = bool(geo[key])
    for key in ("user_agent", "base_url", "country_codes", "cache_file"):
        values[("geocoder", key)] = str(geo[key])
    for key in ("delay_seconds", "timeout_seconds"):
        values[("geocoder", key)] = f"{geo[key]:g}"
    return values


def parser_from_values(values):
    #Build a ConfigParser from the form, as if it had been read from an .ini file.
    parser = configparser.ConfigParser(interpolation=None)
    for section, _title in SECTIONS:
        parser.add_section(section)
    for (section, key), value in values.items():
        if isinstance(value, bool):
            value = "true" if value else "false"
        parser.set(section, key, str(value).strip())
    return parser


def cfg_from_values(values):
    #The settings run() needs. Raises ValueError with a readable message.
    return config_from_parser(parser_from_values(values))


def ini_text(values):
    #The form as a commented config file.
    def v(section, key):
        value = values[(section, key)]
        if isinstance(value, bool):
            return "true" if value else "false"
        return str(value).strip()

    return f"""[region]
name = {v('region', 'name')}
min_lat = {v('region', 'min_lat')}
max_lat = {v('region', 'max_lat')}
min_lon = {v('region', 'min_lon')}
max_lon = {v('region', 'max_lon')}
# ZIP codes must start with one of these (blank = no ZIP check)
zip_prefixes = {v('region', 'zip_prefixes')}

[geocoder]
enabled = {v('geocoder', 'enabled')}
base_url = {v('geocoder', 'base_url')}
# REQUIRED: your app name and your own email (Nominatim blocks generic clients)
user_agent = {v('geocoder', 'user_agent')}
country_codes = {v('geocoder', 'country_codes')}
# Public Nominatim allows at most 1 request per second; values below 1.0 are raised to 1.0
delay_seconds = {v('geocoder', 'delay_seconds')}
timeout_seconds = {v('geocoder', 'timeout_seconds')}
cache_file = {v('geocoder', 'cache_file')}
debug = {v('geocoder', 'debug')}

[output]
# Add county_fips (5-digit state+county FIPS, same as GEOID in Census TIGER county
# layers) and county_name columns, looked up from the final coordinates.
county_codes = {v('output', 'county_codes')}
# Split an address into addr_house_number, addr_street, addr_unit, addr_city,
# addr_state and addr_zip columns:
#   off      no extra columns (default)
#   matched  parts of the address the geocoder matched
#   used     parts of the address that was searched (the address_used column)
address_parts = {v('output', 'address_parts')}
# Coordinate columns to write (at least one must be true):
#   decimal_degrees -> lat_decimal, lon_decimal    dms -> lat_dms, lon_dms
decimal_degrees = {v('output', 'decimal_degrees')}
dms = {v('output', 'dms')}
"""


def read_settings():
    try:
        with open(SETTINGS_FILE, encoding="utf-8") as handle:
            data = json.load(handle)
        return data if isinstance(data, dict) else {}
    except (OSError, ValueError):
        return {}


def write_settings(data):
    try:
        with open(SETTINGS_FILE, "w", encoding="utf-8") as handle:
            json.dump(data, handle, indent=1)
    except OSError:
        pass                                    # remembering is only a convenience


def open_file(path):
    #Open a file with its usual program (Excel for a CSV on most Windows PCs).
    if sys.platform.startswith("win"):
        os.startfile(path)                      # noqa: only exists on Windows
    elif sys.platform == "darwin":
        subprocess.Popen(["open", path])
    else:
        subprocess.Popen(["xdg-open", path])


# ---- The window ---------------------------------------------------------------
class ZingApp(tk.Tk if tk is not None else object):

    def __init__(self):
        super().__init__()
        self.title(f"ZING {VERSION}")
        self.minsize(820, 640)

        self.messages = queue.Queue()            # worker thread -> window
        self.stop_event = threading.Event()
        self.worker = None
        self.closing = False
        self.last_output = None
        self.auto_output = ""                    # output name filled in automatically
        self.settings = read_settings()

        self.input_var = tk.StringVar()
        self.output_var = tk.StringVar()
        self.config_var = tk.StringVar()
        self.status_var = tk.StringVar(value="Pick an input CSV, check the settings, then Run.")
        self.field_vars = {}
        self.field_widgets = {}

        self._build()
        self._load_starting_config()
        self.protocol("WM_DELETE_WINDOW", self._on_close)
        self.after(100, self._poll)

    # -- layout --
    def _build(self):
        outer = ttk.Frame(self, padding=10)
        outer.pack(fill="both", expand=True)
        outer.columnconfigure(0, weight=1)
        outer.rowconfigure(len(LAYOUT) + 2, weight=1)

        files = ttk.LabelFrame(outer, text="Files", padding=8)
        files.grid(row=0, column=0, sticky="ew")
        files.columnconfigure(1, weight=1)
        rows = [("Input CSV", self.input_var, [("Browse...", self._browse_input)]),
                ("Output CSV", self.output_var, [("Browse...", self._browse_output)]),
                ("Config file", self.config_var, [("Load...", self._load_config_dialog),
                                                  ("Save...", self._save_config_dialog)])]
        for row, (label, var, buttons) in enumerate(rows):
            ttk.Label(files, text=label).grid(row=row, column=0, sticky="w", padx=(0, 6), pady=2)
            entry = ttk.Entry(files, textvariable=var)
            entry.grid(row=row, column=1, sticky="ew", pady=2)
            if var is self.config_var:
                entry.state(["readonly"])
            for col, (text, command) in enumerate(buttons, start=2):
                ttk.Button(files, text=text, command=command).grid(row=row, column=col,
                                                                   padx=(6, 0), pady=2)
        ttk.Label(files, text="Leave Output CSV blank for <input>_geocoded.csv next to "
                              "the input. '.csv' is added if missing.",
                  foreground="gray40").grid(row=3, column=1, columnspan=3, sticky="w")

        for box_row, (title, rows) in enumerate(LAYOUT, start=1):
            box = ttk.LabelFrame(outer, text=title, padding=(8, 4))
            box.grid(row=box_row, column=0, sticky="ew", pady=(8, 0))
            for row_label, fields, hint in rows:
                line = ttk.Frame(box)
                line.pack(fill="x", pady=2)
                ttk.Label(line, text=row_label, width=15).pack(side="left")
                for field in fields:
                    self._add_field(line, field)
                if hint:
                    ttk.Label(line, text=hint, foreground="gray40").pack(side="left",
                                                                         padx=(10, 0))

        controls = ttk.Frame(outer)
        controls.grid(row=len(LAYOUT) + 1, column=0, sticky="ew", pady=(10, 4))
        controls.columnconfigure(3, weight=1)
        self.run_button = ttk.Button(controls, text="Run", command=self._start)
        self.run_button.grid(row=0, column=0)
        self.cancel_button = ttk.Button(controls, text="Cancel", command=self._cancel,
                                        state="disabled")
        self.cancel_button.grid(row=0, column=1, padx=6)
        self.open_button = ttk.Button(controls, text="Open output", command=self._open_output,
                                      state="disabled")
        self.open_button.grid(row=0, column=2)
        self.progress = ttk.Progressbar(controls, mode="determinate")
        self.progress.grid(row=0, column=3, sticky="ew", padx=(12, 0))
        ttk.Label(controls, textvariable=self.status_var).grid(
            row=1, column=0, columnspan=4, sticky="w", pady=(4, 0))

        self.log_box = scrolledtext.ScrolledText(outer, height=10, wrap="word",
                                                 state="disabled", font=("Consolas", 9))
        self.log_box.grid(row=len(LAYOUT) + 2, column=0, sticky="nsew")

    def _add_field(self, line, field):
        #One setting on a row: a checkbox, radio buttons, or an (optionally labelled) entry.
        label, kind, width = FIELDS[field]
        if kind == "bool":
            var = tk.BooleanVar()
            widget = ttk.Checkbutton(line, text=label, variable=var)
            widget.pack(side="left", padx=(0, 12))
        elif isinstance(kind, tuple):
            var = tk.StringVar()
            widget = None
            for choice in kind:
                ttk.Radiobutton(line, text=choice.capitalize(), value=choice,
                                variable=var).pack(side="left", padx=(0, 10))
        else:
            var = tk.StringVar()
            if label:
                ttk.Label(line, text=label).pack(side="left", padx=(0, 4))
            widget = ttk.Entry(line, textvariable=var, width=width)
            widget.pack(side="left", padx=(0, 10))
        self.field_vars[field] = var
        self.field_widgets[field] = widget

    # -- form values --
    def _get_values(self):
        values = {}
        for (section, key), var in self.field_vars.items():
            values[(section, key)] = var.get()
        return values

    def _set_values(self, values):
        for field, value in values.items():
            if field in self.field_vars:
                self.field_vars[field].set(value)

    def _load_starting_config(self):
        #The last config used, else zing's default config, else built-in defaults.
        for path in (self.settings.get("config", ""),
                     os.path.join(HERE, DEFAULT_CONFIG)):
            if path and os.path.isfile(path) and self._load_config(path, quiet=True):
                return
        self._set_values(values_from_cfg(load_config("")))  # "" reads nothing
        self.config_var.set("(built-in defaults)")

    def _load_config(self, path, quiet=False):
        try:
            cfg = load_config(path)
        except (ValueError, configparser.Error) as err:
            if not quiet:
                messagebox.showerror("Config file", f"Could not load {path}:\n\n{err}")
            return False
        self._set_values(values_from_cfg(cfg))
        self.config_var.set(path)
        self.settings["config"] = path
        write_settings(self.settings)
        return True

    # -- buttons --
    def _browse_input(self):
        start = os.path.dirname(self.input_var.get()) or self.settings.get("folder", HERE)
        path = filedialog.askopenfilename(
            title="Input CSV", initialdir=start,
            filetypes=[("CSV files", "*.csv"), ("All files", "*.*")])
        if not path:
            return
        self.input_var.set(path)
        self.settings["folder"] = os.path.dirname(path)
        write_settings(self.settings)
        # Suggest an output name unless the user typed their own
        if self.output_var.get() in ("", self.auto_output):
            self.auto_output = choose_output_path(path, None)
            self.output_var.set(self.auto_output)

    def _browse_output(self):
        current = self.output_var.get() or (
            choose_output_path(self.input_var.get(), None) if self.input_var.get() else "")
        path = filedialog.asksaveasfilename(
            title="Save results as", defaultextension=".csv",
            initialdir=os.path.dirname(current) or self.settings.get("folder", HERE),
            initialfile=os.path.basename(current) if current else "",
            filetypes=[("CSV files", "*.csv"), ("All files", "*.*")])
        if path:
            self.output_var.set(path)

    def _load_config_dialog(self):
        path = filedialog.askopenfilename(
            title="Load config", initialdir=HERE,
            filetypes=[("Config files", "*.ini"), ("All files", "*.*")])
        if path:
            self._load_config(path)

    def _save_config_dialog(self):
        values = self._get_values()
        try:
            cfg_from_values(values)              # don't save settings zing can't use
        except ValueError as err:
            messagebox.showerror("Settings", f"Fix this setting first:\n\n{err}")
            return
        current = self.config_var.get()
        path = filedialog.asksaveasfilename(
            title="Save config as", defaultextension=".ini",
            initialdir=os.path.dirname(current) if os.path.isfile(current) else HERE,
            initialfile=os.path.basename(current) if os.path.isfile(current) else "config.ini",
            filetypes=[("Config files", "*.ini"), ("All files", "*.*")])
        if not path:
            return
        try:
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(ini_text(values))
        except OSError as err:
            messagebox.showerror("Config file", f"Could not save {path}:\n\n{err}")
            return
        self.config_var.set(path)
        self.settings["config"] = path
        write_settings(self.settings)
        self.status_var.set(f"Settings saved to {os.path.basename(path)}.")

    def _start(self):
        input_path = self.input_var.get().strip()
        if not input_path:
            messagebox.showwarning("Input", "Choose an input CSV first.")
            return
        if not os.path.isfile(input_path):
            messagebox.showerror("Input", f"Can't find the input file:\n{input_path}")
            return
        try:
            cfg = cfg_from_values(self._get_values())
        except ValueError as err:
            messagebox.showerror("Settings", f"Fix this setting first:\n\n{err}")
            return
        problem = user_agent_problem(cfg["geocoder"]["user_agent"])
        if cfg["geocoder"]["enabled"] and problem:
            messagebox.showerror(
                "User agent required",
                f"Before geocoding, {problem}.\n\nEnter your app name and your own email "
                "in the Geocoder box, like:\n    zing/1.1 (yourname@ohio.edu)\n\n"
                "Nominatim blocks requests that don't identify who is sending them.")
            widget = self.field_widgets.get(("geocoder", "user_agent"))
            if widget is not None:
                widget.focus_set()
                widget.select_range(0, "end")
            return
        # Keep the cache next to zing.py (as when zing.py is run from its folder)
        cache = cfg["geocoder"]["cache_file"]
        if cache and not os.path.isabs(cache):
            cfg["geocoder"]["cache_file"] = os.path.join(HERE, cache)

        self.log_box.configure(state="normal")
        self.log_box.delete("1.0", "end")
        self.log_box.configure(state="disabled")
        self.progress.configure(value=0, maximum=1)
        self.stop_event.clear()
        self.last_output = None
        self.run_button.configure(state="disabled")
        self.cancel_button.configure(state="normal")
        self.open_button.configure(state="disabled")
        self.status_var.set("Running...")

        output = self.output_var.get().strip() or None
        source = self.config_var.get()
        self.worker = threading.Thread(target=self._work,
                                       args=(input_path, cfg, output, source), daemon=True)
        self.worker.start()

    def _work(self, input_path, cfg, output, source):
        #Runs in the background thread. Never touches the window: sends messages instead.
        result = None
        try:
            self.messages.put(("log", f"ZING version {VERSION}"))
            self.messages.put(("log", f"Region '{cfg['name']}', settings from "
                                      f"{source} (as shown in the window)"))
            result = run(input_path, cfg, output,
                              log=lambda text: self.messages.put(("log", text)),
                              progress=lambda done, total: self.messages.put(
                                  ("progress", done, total)),
                              stop_event=self.stop_event)
        except Exception:                        # show the error instead of failing silently
            self.messages.put(("log", "Unexpected error:\n" + traceback.format_exc()))
        finally:
            self.messages.put(("done", result))

    def _cancel(self):
        self.stop_event.set()
        self.cancel_button.configure(state="disabled")
        self.status_var.set("Cancelling after the current row...")

    def _open_output(self):
        if self.last_output and os.path.exists(self.last_output):
            try:
                open_file(self.last_output)
            except OSError as err:
                messagebox.showerror("Open output", str(err))

    def _on_close(self):
        if self.worker is not None and self.worker.is_alive():
            if not messagebox.askyesno("Quit", "ZING is still running. Stop it and quit?\n"
                                       "(Rows done so far are kept.)"):
                return
            self.closing = True                  # quit once the run has saved its files
            self._cancel()
            return
        self.destroy()

    # -- messages from the worker --
    def _poll(self):
        try:
            while True:
                message = self.messages.get_nowait()
                kind = message[0]
                if kind == "log":
                    self.log_box.configure(state="normal")
                    self.log_box.insert("end", message[1].rstrip("\n") + "\n")
                    self.log_box.see("end")
                    self.log_box.configure(state="disabled")
                elif kind == "progress":
                    done, total = message[1], message[2]
                    self.progress.configure(maximum=max(total, 1), value=done)
                    self.status_var.set(f"Row {done} of {total}")
                elif kind == "done":
                    self._finished(message[1])
        except queue.Empty:
            pass
        self.after(100, self._poll)

    def _finished(self, result):
        self.run_button.configure(state="normal")
        self.cancel_button.configure(state="disabled")
        if self.closing:
            self.destroy()
            return
        if result:
            self.last_output = result
            self.open_button.configure(state="normal")
            stopped = " (cancelled)" if self.stop_event.is_set() else ""
            self.status_var.set(f"Done{stopped}: {result}")
        else:
            self.status_var.set("Stopped: see the messages below.")


def gui_main():
    if tk is None:
        say("The GUI window needs tkinter, which this Python does not have.")
        say("Use the command line instead:  python zing.py <input.csv> [config.ini] [-o OUTPUT]")
        return
    if sys.platform.startswith("win"):
        try:                                     # sharp text on high-DPI screens
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except (AttributeError, OSError):
            pass
    app = ZingApp()
    app.mainloop()


if __name__ == "__main__":
    if len(sys.argv) == 1:
        gui_main()                    # no arguments: open the window
    else:
        main()                        # arguments: command line
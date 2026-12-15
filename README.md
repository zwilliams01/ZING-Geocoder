```text
 _____                _          ___                         _ _ _     _      
|__  /__ _ _ __   ___( )___     |_ _|_ __   ___ _ __ ___  __| (_) |__ | | ___ 
  / // _' | '_ \ / _ \// __|     | || '_ \ / __| '__/ _ \/ _` | | '_ \| |/ _ \
 / /| (_| | | | |  __/ \__ \     | || | | | (__| | |  __/ (_| | | |_) | |  __/
/____\__,_|_| |_|\___| |___/    |___|_| |_|\___|_|  \___|\__,_|_|_.__/|_|\___|
 _   _                     ____                          _           _        
| \ | | _____      __     / ___| ___  ___   ___ ___   __| | ___ _ __| |       
|  \| |/ _ \ \ /\ / /    | |  _ / _ \/ _ \ / __/ _ \ / _` |/ _ \ '__| |       
| |\  |  __/\ V  V /     | |_| |  __/ (_) | (_| (_) | (_| |  __/ |  |_|       
|_| \_|\___| \_/\_/       \____|\___|\___/ \___\___/ \__,_|\___|_|  (_)                
```
--------------------------------------------------------------------------------------------------------

REQUIRED: Edit user_agent in the settings (line 12 in the config file) with a personal identifier in 
          the parentheses. Emails work well for this.
          Nominatim blocks generic clients!

USAGE: python zing.py 

CLI USAGE:  python zing.py <input.csv> [config.ini] [-o OUTPUT.csv (optional)]
    -o / --output  where to write the results. A file name, or an existing folder
                   (then <input>_geocoded.csv is written inside it).
                   Default: <input>_geocoded.csv next to the input file.
    If you are unable to use tkinter, execute like this. tkinter is only used for the GUI.

--------------------------------------------------------------------------------------------------------

INFO:

This program geocodes addresses into lat/long coordinates for processing in GIS applications.
It parses .csv files and creates uniform addresses from inconsistent data and searches for likely 
alternatives if results are not acceptable. All changes/fallbacks are noted for review.

The GUI settings/config file lets you specify which geocoding service you'd like to use, as well as 
set custom bounding boxes for coordinate validation and toggle other settings.
This tool has been tuned with Nominatim in mind, so I can't guarantee how accurate results will be
if you try other services.
ZING has only been tuned with US addresses at the moment. More may come in the future.

By default, or in the absence of valid config parameters, the program sets the bounding box to 
encompasses all of Ohio. In general, you should make the box as small as possible for your
dataset for accuracy-checking purposes.
The included config_ovrdc.ini uses a smaller box limited to southern Ohio. 

Input CSV may have:
  - latitude/longitude columns (lat, latitude, y / lon, lng, long, longitude, x)
  - address column(s), holding comma-separated address information
    (address, addr, full_address, street_address, location)
  - other columns will be carried over unchanged to the output file.

Every row goes to <points>_checked.csv with these columns added:
  lat_decimal, lon_decimal, lat_dms, lon_dms, source, status, review_reason, matched_address, 
  address_used, match_type

Status values:
  OK        coordinates were fine, or the geocoder's first answer was fine
  ACCEPTED  a result was accepted after a change (retry, fix or fallback);
            see review_reason for what happened so it can be checked later
  FAILED    could not be resolved; coordinates are left blank. fix manually

--------------------------------------------------------------------------------------------------------

Zane Williams, December 2026

Made with Python version 3.13.1

Send questions/suggestions/bug reports to: zw895218@ohio.edu

--------------------------------------------------------------------------------------------------------

VERSION = 1.1 
CHANGELOG
v1.0 -> v1.1
- Refined a few search fallbacks
- Added output file path change option to run command (-o [name])
- Added address parts separator, toggle in config
- Added a GUI! 

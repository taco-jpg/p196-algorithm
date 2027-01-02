#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 verify.py
python3 bulk.py
python3 alltargets.py
g++ -O3 -std=c++17 search.cpp -o search
for p in 2 3 4; do ./search "$p" 2000000; done

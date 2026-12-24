#!/bin/sh
set -eu
python3 calculation/bands/periodic/port-pumping-criterion/protected_pump.py
python3 calculation/bands/periodic/port-pumping-criterion/independent_bigint.py
python3 calculation/bands/periodic/port-pumping-criterion/port_classes.py

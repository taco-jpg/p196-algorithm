#!/bin/sh
set -eu
python3 calculation/new_structures/boundaries/two-width-protected-port-pumping/protected_pump.py
python3 calculation/new_structures/boundaries/two-width-protected-port-pumping/independent_bigint.py
python3 calculation/new_structures/boundaries/two-width-protected-port-pumping/port_classes.py

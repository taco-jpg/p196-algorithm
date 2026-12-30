#!/usr/bin/env bash
set -euo pipefail
python3 calculation/digit-carry/carry-perturbations/weight4/primary.py
python3 calculation/digit-carry/carry-perturbations/weight4/independent.py

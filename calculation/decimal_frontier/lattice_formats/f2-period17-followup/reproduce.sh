#!/bin/sh
# From the directory containing these files, on a machine with 8 GB+ RAM:
# sh reproduce.sh; all exact control runs and 17 per-stream checks are performed.
set -eu
cd "$(dirname "$0")"
c++ -O3 -std=c++17 compact_automaton.cpp -o compact_automaton
c++ -O3 -std=c++17 mirror_automaton.cpp -o mirror_automaton
c++ -O3 -std=c++17 independent_mirror.cpp -o independent_mirror
nice -n 10 python3 -u verify.py

#!/usr/bin/env bash
set -euo pipefail
src=$(realpath "$1")
out=$(realpath "$2")
cd "$out"
g++ -O3 -std=c++20 -I"$src" "$OLDPWD/factors.cpp" -o factors
for arg in "180 0 9 3" "325 0 8 2" "325 1 7 2" "485 2 5 2" "600 0 9 1" "950 1 5 1"; do
  name=f${arg// /_}
  ./factors $arg 1200000 "$name" > "$name.log"
done

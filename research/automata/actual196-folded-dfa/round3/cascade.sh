#!/usr/bin/env bash
set -eu
src=$(realpath "$1")
base=$(realpath "$(dirname "$0")")
cd "$2"
g++ -std=c++20 -O3 -I"$src" "$base/cascade.cpp" -o cascade
for d in 1 2 3 4 5;do
 ./cascade "$d" 260000 0 12 > "d$d.log"
done

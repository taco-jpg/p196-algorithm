#!/bin/bash
# Corridor-width runs of the repo's moving-wall SAT hunter (hunt_mws5.py -> mw_sat5 `comoving`) without
# installing minisat/cadical: bin/minisat and bin/cadical are CLI shims over the PyPI package python-sat
# (primary CaDiCaL 1.5.3; the hunter's retry-on-timeout "cadical" is Kissat 4.0.4).
#
#   pip install python-sat                      # once
#   calculation/boundaries/moving-wall/wide-corridor-search/sweep.sh <Wcor> <timeout_s> <lat:N:D> [<lat:N:D> ...] [-- <bands>]
#   e.g.  sweep.sh 16 180 rec0:28:10             # all centre-bearing bands
#         sweep.sh 14 600 rec0:76:10 -- "10,10,4"  # only the N76 fixture's inner band (N76AssemblyMod11/Data.lean)
#
# Prints the hunter's job count, its SUMMARY line and a "JACKPOT SAT" line for any satisfiable job.
HERE=$(cd "$(dirname "$0")" && pwd); REPO=$(cd "$HERE/../../../.." && pwd)
export PATH="$HERE/bin:$PATH"
cd "$REPO" || exit 1
W=$1; TO=$2; shift 2
specs=(); bands=all
while [ $# -gt 0 ]; do
  if [ "$1" = "--" ]; then bands=$2; break; fi
  specs+=("$1"); shift
done
for spec in "${specs[@]}"; do
  lat=${spec%%:*}; rest=${spec#*:}; N=${rest%%:*}; D=${rest#*:}
  echo "=== $lat N=$N D=$D Wcor=$W bands=$bands start $(date +%T)"
  python3 calculation/boundaries/moving-wall/carry-corridors/hunt_mws5.py "$lat" "$N" "$D" "$W" "$TO" auto "$bands" 2>&1 |
    grep --line-buffered -E "bands,|SUMMARY|JACKPOT|Traceback|Error"
done
echo "ALL DONE $(date +%T)"

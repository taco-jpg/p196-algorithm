#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
cd "$work"
case "${1:-quick}" in
  search)
    g++ -O3 -std=c++20 "$src/arrival_search.cpp" -o "$work/search"
    for args in '99 104 12 1' '64 104 9 1' '58 104 5 9' '31 104 3 9' '78 100 8 2' '65 104 9 2' '64 105 9 3' '79 104 8 5' '88 118 8 1'; do
      echo "$args"
      "$work/search" "${FILTER6:?Use an absolute path to filter6.dfa}" $args 120000 32
    done >arrival-search.log
    cmp arrival-search.log "$src/arrival-search.log"
    ;;
  quick) cp "$src/arrival-search.log" . ;;
  lean)
    lean --version | grep -F 'version 4.19.0'
    (cd "$src/../../../lean" && sha256sum -c "$src/dependencies.sha256")
    export LEAN_PATH="${P196_LEAN_OBJECTS:?Use the verified dependency root}:$work"
    for m in PaddedAliases ResetTraces ArrivalCore ArrivalCases; do
      cp "$src/$m.lean.in" "$m.lean"
      timeout 1200 lean -j2 -o "$m.olean" "$m.lean" | tee "$m.log"
      cmp "$src/$m.log" "$m.log"
    done
    if [[ -n "${CHECKER:-}" ]]; then "$CHECKER" -v ArrivalCore ArrivalCases; fi
    exit ;;
  *) exit 2 ;;
esac
python3 "$src/make_arrival.py" "${FILTER6:?Use an absolute path to filter6.dfa}"
cmp ArrivalCases.lean "$src/ArrivalCases.lean.in"
cmp arrival-witnesses.json "$src/arrival-witnesses.json"

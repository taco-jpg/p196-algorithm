#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
project="$(cd ../../.. && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
cd "$work"
case "${1:-quick}" in
  tables)
    python3 "$src/verify_tables.py" "${FILTER6:?Use an absolute path to filter6.dfa}" >matrix-paths.jsonl
    cmp matrix-paths.jsonl "$src/matrix-paths.jsonl"
    ;;
  quick|lean) cp "$src/matrix-paths.jsonl" . ;;
  *) exit 2 ;;
esac
python3 "$src/make_proofs.py"
python3 "$src/make_traces.py"
for m in PaddedAliases ResetTraces; do cmp "$m.lean" "$src/$m.lean.in"; done
[[ "${1:-quick}" == lean ]] || exit 0
lean --version | grep -F 'version 4.19.0'
(cd "$project/lean" && sha256sum -c "$src/dependencies.sha256")
export LEAN_PATH="${P196_LEAN_OBJECTS:-$work/objects}:$work"
if [[ -z "${P196_LEAN_OBJECTS:-}" ]]; then
  while read -r digest p; do
    mkdir -p "objects/$(dirname "$p")"
    (cd "$project/lean" && timeout 1200 lean -j2 -o "$work/objects/${p%.lean}.olean" "$p")
  done < "$src/dependencies.sha256"
fi
for m in PaddedAliases ResetTraces; do
  timeout 1200 lean -j2 -o "$m.olean" "$m.lean" | tee "$m.log"
  cmp "$m.log" "$src/$m.log"
done
if [[ -n "${CHECKER:-}" ]]; then "$CHECKER" -v PaddedAliases ResetTraces; fi

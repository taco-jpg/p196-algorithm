#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 probe_layers.py > "$work/probe.log"
cmp "$work/probe.log" probe-layers.log
bash replay-guard.sh
cd "$work"
[[ "${1:-quick}" == lean ]] || exit 0
lean --version | grep -F 'version 4.19.0'
(cd "$src/../../../lean" && sha256sum -c "$src/dependencies.sha256")
export LEAN_PATH="${P196_LEAN_OBJECTS:?Supply parent dependency root}:$work"
for m in PaddedAliases ImagePrefix ImagePadding ImageFork GuardRows GuardTable GuardLogic Guard196 ForwardPath BackReader FoldedRank ForwardTower BamCheck CollisionLayer ForwardSafety; do
  cp "$src/$m.lean.in" "$m.lean"
  timeout 1200 lean -j2 -o "$m.olean" "$m.lean" | tee "$m.log"
  cmp "$src/$m.log" "$m.log"
  if [[ -n "${CHECKER:-}" ]]; then "$CHECKER" -v "$m"; fi
done

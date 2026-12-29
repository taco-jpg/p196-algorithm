#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
work="$(mktemp -d)"
printf 'Reproduction files retained in %s\n' "$work"
lean --version | grep -F 'version 4.19.0'
sha256sum -c SHA256SUMS
base64 -d objects/RelativeMask.olean.gz.b64 | gzip -dc > "$work/RelativeMask.olean"
cd "$work"
export LEAN_PATH="$work:${P196_OBJECTS:?Set P196_OBJECTS to the built main import directory}"
ulimit -s 131072
for name in ExactJoin GuardedRows SwitchControl DistantAlias GuardedSwitch WidthTime SharpWidth WidthAlias Parity93 Price93 Image93 CarryOrientation CarryCharge SharpRuns CarryWindow; do
  args=(-j2)
  case "$name" in Parity93|Price93|Image93|CarryOrientation|CarryCharge|SharpRuns|CarryWindow) args=(-j1 -s131072) ;; esac
  cp "$src/$name.lean.in" "$name.lean"
  cp "$src/${name}Audit.lean.in" "${name}Audit.lean"
  lean "${args[@]}" -o "$name.olean" "$name.lean"
  sha256sum "$name.olean" > "$name.digest"
  "${CHECKER:?Set CHECKER to Lean4Checker}" -v "$name"
  lean "${args[@]}" "${name}Audit.lean"
  sha256sum -c "$name.digest"
done

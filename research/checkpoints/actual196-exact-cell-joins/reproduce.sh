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
for name in ExactJoin GuardedRows SwitchControl DistantAlias GuardedSwitch WidthTime SharpWidth WidthAlias; do
  cp "$src/$name.lean.in" "$name.lean"
  cp "$src/${name}Audit.lean.in" "${name}Audit.lean"
  lean -j2 -o "$name.olean" "$name.lean"
  sha256sum "$name.olean" > "$name.digest"
  "${CHECKER:?Set CHECKER to Lean4Checker}" -v "$name"
  lean -j2 "${name}Audit.lean"
  sha256sum -c "$name.digest"
done

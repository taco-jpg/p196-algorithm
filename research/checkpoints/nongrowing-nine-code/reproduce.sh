#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
provider=$(cd "$1" && pwd)
work=$(mktemp -d)
echo "Local verification directory $work"
mkdir -p "$work/P196/Direct196Inverse"
ln -s "$provider/P196/Foundations" "$work/P196/Foundations"
cd "$work"
export LEAN_PATH="$work:$provider"
export LEAN_NUM_THREADS=1
lean --version
sha256sum P196/Foundations/LychrelDigitSums.olean
for module in NineCode Deletion OddSharp OddOrbit; do
  path=P196/Direct196Inverse/$module
  cp "$root/$module.lean.in" "$path.lean"
  cp "$root/${module}Audit.lean.in" "${module}Audit.lean"
  lean -j1 -D Elab.async=false -D warningAsError=true -o "$path.olean" "$path.lean"
  lean4checker "P196.Direct196Inverse.$module"
  lean -j1 -D Elab.async=false -D warningAsError=true "${module}Audit.lean"
  sha256sum "$path.lean" "$path.olean"
done

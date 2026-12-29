#!/usr/bin/env bash
set -euo pipefail
base=$PWD
obj=$(mktemp -d)
export LEAN_PATH="$obj"
flags=(--trust=0 -j1 -DElab.async=false)
lean --version
cd "$base/lean"
for m in P196/Foundations/LychrelDigitSums P196/Agent107FoldedTransducer/Agent107Transducer{Defs,Path,Output} P196/Agent104P620Witness/{PrefixInverse,ActualPrefix,PalindromeBridge} P196/Agent119EightFamilies/EightFamilies P196/Drafts/Agent103ResidualFive/ResidualFiveShape
do
  mkdir -p "$obj/$(dirname "$m")"
  lean "${flags[@]}" -o "$obj/$m.olean" "$m.lean"
done
src="$base/research/checkpoints/decimal-fam5-inverse"
mkdir "$obj/work"
cd "$obj/work"
for f in "$src"/*.lean.txt
do
  cp "$f" "$(basename "$f" .txt)"
done
for m in FamInverse FamTables FamOrbit
do
  lean "${flags[@]}" -o "$obj/$m.olean" "$m.lean"
  sha256sum "$m.lean" "$obj/$m.olean"
  lean4checker "$m"
done
lean "${flags[@]}" FamAudit.lean


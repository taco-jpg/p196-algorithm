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
for m in P196/Agent101DigitSplit/Agent101DigitPairs \
  P196/Agent101DigitSplit/Agent101MultiplicityBounds \
  P196/Agent101DigitSplit/Agent101SplitEnumeration \
  P196/Agent101DigitSplit/Agent101NumericFibers \
  P196/Agent105AllPredecessors/Agent101ProfileExtraction \
  P196/Agent105AllPredecessors/Agent105WordFiber9df76b \
  P196/Drafts/Agent103ResidualFiveFibers/ResidualFiveFibers \
  P196/ResidualFivePredecessorDigitMass/ListMass \
  P196/Agent105NumericDecoder/Agent105DecoderLocal9df76b \
  P196/Agent105NumericDecoder/Agent105DecoderScan9df76b \
  P196/ResidualFivePredecessorCount/ScanSupport \
  P196/Drafts/Agent19Session8ff2acAgent19Session8ff2ac/ResidualFivePredecessorFilter \
  P196/Agent2SaturatedProfile/ExteriorCharge \
  P196/ResidualFivePredecessorDigitMass/ScanMass \
  P196/Agent105InverseBoundaries/Agent105WidthSupport9df76b \
  P196/Agent105NumericDecoder/Agent105DecoderTarget9df76b \
  P196/Agent105NumericDecoder/Agent105NumericDecoder9df76b \
  P196/Agent105AllPredecessors/Agent105DecodedFiber9df76b \
  P196/Agent105AllPredecessors/Agent105Predecessors9df76b \
  P196/ResidualFivePredecessorCount/DecoderBridge \
  P196/ResidualFivePredecessorCount/OuterReduction \
  P196/ResidualFivePredecessorDigitMass/Wrapper \
  P196/ResidualFivePredecessorDigitMass/Basic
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
for m in FamInverse FamTables FamOrbit FamSpacing FamCounts
do
  lean "${flags[@]}" -o "$obj/$m.olean" "$m.lean"
  sha256sum "$m.lean" "$obj/$m.olean"
  lean4checker "$m"
done
lean "${flags[@]}" FamAudit.lean

lean "${flags[@]}" FamAuditCounts.lean

# Signed arithmetic from the pinned checkpoint in PR #527.
# Fetch its exact commit into the local object store if missing.
pin=bb4bb170ed3594390646eb7fd36839dc8b67f94e
if ! git -C "$base" cat-file -e "$pin^{commit}" 2>/dev/null
then
  git -C "$base" fetch --no-tags origin "$pin"
fi
cd "$base/lean"
for m in P196/Drafts/Agent120NeutralBandCalibration/A120Base \
  P196/Drafts/Agent120NeutralBandCalibration/A120Template \
  P196/LatticeBand/Band \
  P196/Drafts/D20261015Agent2ComplementarySearchAlternatingCharge/AlternatingCharge \
  P196/PaperMod11/Words
do
  mkdir -p "$obj/$(dirname "$m")"
  lean "${flags[@]}" -o "$obj/$m.olean" "$m.lean"
done
cd "$obj/work"
for m in Alternating121 CarryMemory
do
  git -C "$base" show "$pin:research/checkpoints/canonical-alternating-121/$m.lean.in" > "$m.lean"
done
echo "0a7564ae5dba0938ba1dab195b75b17f902b620c030ae770b2e87f89333f25ff  Alternating121.lean" | sha256sum -c -
echo "5931ec69989c25c1c3ab59b09a9b52bef983a0ecdb2306737d9c5666326db408  CarryMemory.lean" | sha256sum -c -
for m in Alternating121 CarryMemory
do
  lean "${flags[@]}" -o "$obj/$m.olean" "$m.lean"
done
for m in FamGap FamOdd
do
  lean "${flags[@]}" -o "$obj/$m.olean" "$m.lean"
  sha256sum "$m.lean" "$obj/$m.olean"
  lean4checker "$m"
done
lean "${flags[@]}" FamAuditGap.lean

for m in FamStrip FamResidue
do
  lean "${flags[@]}" -o "$obj/$m.olean" "$m.lean"
  sha256sum "$m.lean" "$obj/$m.olean"
  lean4checker "$m"
done
lean "${flags[@]}" FamAuditResidue.lean

for m in FamAdjacent FamComplement FamPartner
do
  lean "${flags[@]}" -o "$obj/$m.olean" "$m.lean"
  sha256sum "$m.lean" "$obj/$m.olean"
  lean4checker "$m"
done
lean "${flags[@]}" FamAuditPartner.lean

cd "$base/lean"
for m in P196/Agent107FoldedTransducer/Agent107Transducer{Input,Numeric}
do
  sha256sum "$m.lean"
  lean "${flags[@]}" -o "$obj/$m.olean" "$m.lean"
done
cd "$obj/work"

for m in FamRecover FamSquare FamLift FamUnique
do
  lean "${flags[@]}" -o "$obj/$m.olean" "$m.lean"
  sha256sum "$m.lean" "$obj/$m.olean"
  lean4checker "$m"
done
lean "${flags[@]}" FamAuditUnique.lean

for m in FamExtra FamThree
do
  lean "${flags[@]}" -o "$obj/$m.olean" "$m.lean"
  sha256sum "$m.lean" "$obj/$m.olean"
  lean4checker "$m"
done
lean "${flags[@]}" FamAuditThree.lean

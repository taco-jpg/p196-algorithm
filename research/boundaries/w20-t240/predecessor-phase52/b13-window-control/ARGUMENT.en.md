> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/b13-window-control/ARGUMENT.md). The [preserved original](ARGUMENT.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Complete B14 wrap control on original45–53

Status: SOURCE COMPLETE; compilation, official replay, and axiom audit pending.

The endpoint `W20ScalarT240.Terminal53B13WindowControl.eight_complete_edges_with_wrap` checks nine shared width23 coefficient words at actual times125 through133. The same word is the target of one edge and source of the next. It retains original `edgeB`, both true normalization exits, each stationary appended-cell guard, and each moving consumed marker.

This is a new coherent history. The earlier two-edge control849bbb11 remains unchanged; its seventh coefficients differ. No extension of that older literal was assumed.

## Actual words

Here `r(n,v)` abbreviates `List.replicate n v` only in this document.

| Actual time | Complete word |
|---:|---|
|125|[4,7,13,1,11,3] ++ r(17,4)|
|126|[9,15,6,4,2,7] ++ r(17,8)|
|127|[13,5,12,10,6,9,15] ++ r(16,16)|
|128|[7,12,5,1,14,9,11] ++ r(16,14)|
|129|[10,8,6,6,5,2,7] ++ r(16,10)|
|130|[0,17,12,12,10,4,15,1] ++ r(15,2)|
|131|[6,8,11,6,4,5,10,7,3] ++ r(14,4)|
|132|[13,17,2,13,8,11,0,15,6] ++ r(14,8)|
|133|[12,10,6,12,10,2,6,12,14] ++ r(14,16)|

All words have length23, coefficients≤18, and the genuine scalar terminal coefficient for their actual time. No80-period equation identifies different rows.

## Original carry ports

| Time | Actual low inlet | Actual high exit | Actual scalar carry | Advance |
|---:|---:|---:|---:|---:|
|125|1|0|0|0|
|126|0|1|0|0|
|127|1|1|1|0|
|128|0|0|1|1|
|129|0|1|1|0|
|130|1|0|0|0|
|131|1|0|0|0|
|132|0|1|0|1|

Each low normalization exits at the displayed scalar carry. The high normalization begins at that same actual scalar carry and exits at the displayed exterior port. The consumed markers are7 at128 and 5 at132. Stationary target scalar guards are8,16,14,2,4,8 at125,126,127,129,130,131 respectively.


## Normalized digit calculation

The low column is `(norm Q (leftLow t (cut t))).1`. The high column is `(norm Q.reverse (scalarCarry t)).1.reverse`, displayed in source order. These explicit calculations explain the proposed closed Lean certificate; they are not a separate compiler receipt.

| Actual time | Low digits | High digits in source order |
|---:|---|---|
|125|[5,7,3,2,1,4] ++ r(17,4)|[4,8,3,2,1,3] ++ r(17,4)|
|126|[9,5,7,4,2,7] ++ r(17,8)|[0,5,6,4,2,7] ++ r(17,8)|
|127|[4,6,2,1,7,9,5] ++ r(16,7)|[3,6,3,0,7,0,6] ++ r(16,7)|
|128|[7,2,6,1,4,0,2] ++ r(16,5)|[8,2,5,2,5,0,2] ++ r(16,5)|
|129|[0,9,6,6,5,2,7,0] ++ r(15,1)|[0,8,6,6,5,2,8,1] ++ r(15,1)|
|130|[1,7,3,3,1,5,5,2] ++ r(15,2)|[1,8,3,3,0,5,5,1] ++ r(15,2)|
|131|[7,8,1,7,4,5,0,8,3] ++ r(14,4)|[6,9,1,6,4,6,0,7,3] ++ r(14,4)|
|132|[3,8,3,3,9,1,1,5,7] ++ r(14,8)|[4,7,3,3,9,1,1,5,6] ++ r(14,8)|

For clock0, summing aligned digits gives the same next word. For clock1, the original raw window uses the genuine preceding exterior digit and scalar terminal digit. Its stationary crop or moving drop then gives the listed next word. In particular, the moving128 raw word consumes7 and appends10; moving132 consumes5 and appends16.

## Same-word wrap and temporal relation

At126 the actual fifth/sixth coefficients are2/7, with both source depth6 carries0. The complete126 edge produces the actual127 prefix `[13,5,12,10,6,9]`. Its depth6 low/high carries are0/1. At128 the same retained wrap gives prefix `[7,12,5,1,14,9]`, with depth6 low/high carries1/1. At129 the actual fifth is5 and its inward carry at depth5 is0.

The later shared words realize the Y8 history:
- actual130 fifth10;
- actual131 fifth4 and inward carry at depth5 equal0;
- actual132 take5 equal`[13,17,2,13,8]`;
- actual133 take4 equal`[12,10,6,12]`.

The actual132 inward carry at depth5 is1, whereas actual129 inward carry at depth5 is0. These are different normalization outputs on different shared rows; the source does not identify them. The actual133 inward carry at depth4 is1.

## Why the complementary nine-tail premises do not apply

The moving-nine dual obstruction requires source low/high carries0/1 at the relevant depth and target inward carry1. The retained128 wrap instead has source low/high carries1/1, while the actual129 inward carry is0. The127 edge has clock0, so it is not an instance of the stationary clock1 theorem. The new126 edge supplies genuine earlier history rather than an independent guessed inlet.

## Scope and reproducibility

The source contains one closed `decide +kernel` endpoint and its matching `#print axioms`. It imports only the existing `P196.W20ScalarT240.JointPhysical`; no provisional branch-classification theorem is imported. The original `edgeB` verifies the full width23 words, both normalization exits, all crop/append conditions, and all eight transitions.

This source is a control for a necessary local relation. It gives no240-row `capsB` witness, no predecessor before125, no successor after133, and no P196 decision. It does not claim that the earlier frozen849 literal extends. The mathematical implication isolated is that a valid exclusion of this branch must use information beyond these eight complete edges or a global closure condition.

Canonical candidate source: `P196/W20ScalarT240/Terminal53B13WindowControl.lean`.
Git blob: `eb662a3b465aa196188a4cdda4cfe5107bee0570`.
SHA256: `8550af5ee251aa97c6763b349100dff29f80606a5fba9fd352df5e66fde832e8`.
The source remains excluded from the verified build until canonical compilation, official same-object replay, and axiom audit pass.

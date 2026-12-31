# SAME q6=17 zero-exit8: exact ninth-column return restriction

Status: SOURCE_ONLY_UNCOMPILED. Selected source a3267b04e843c4c2e0923da2b655d0536f3e147d.
The entire preceding result 3c7b891f85ea1a0c2d4547058d66c7ce246e7eeb is the first conjunct.

## Exact nonapplication boundary

ZeroBackLowExit requires q8 in {7,8} and reflected p9=0. The supplied state has q8 in {0,9} and reflected p9=1. MixedLowExitState and ThreeLowExitState require q8=7 and positive g8, while the supplied g8 is0. These existing classifiers are not applied. The new implication uses the actual next cells, the existing complete SourceGuard extraction, and the existing FirstGReturn definition.

Write αx_j=carry x j and βx_j=carry x (width−j). The older r row is distinct from Rout=nextColumns g P.

## Supplied room and physical cells

The inherited System gives8<L, W=L+1 and P=W+1, hence9<W. Every column9 cell used here is a genuine interior cell of widthW orP. No cell9 of widthL, new ancestor, extra age or replacement canonical word is required.

The forced-exit record supplies g8=0, αh9=αp9=1, βh9=0 and βp9=1. The SAME h→p and p→g equations are:

p9 +10αh10 =2h9+1+βh10,
g9 +10(αp10+1)=2p9+1+βp10.

The true backward carries give h9≤9 and p9≥9; therefore αp10=1. The first equation gives h9≥4. If g9=0, the second forces p9=9 and βp10=1. The first then gives h9=4 or9, with βh10=0.

## Complete guard at column9

The retained full low exit8 supplies αg9=0, βg8=0 and αRout9=1. The actual growing g cell is

Rout9+10αg10=g9+βg9.

If g9≥10, true carries force αg10=βg9=1, so Rout9=g9−9. Existing GuardedAlphabet at Rout9 then allows only10≤g9≤13 or g9=18. If g9≤8, both carries are0 and Rout9=g9, so the same guard forces g9≤4. The intermediate g9=9 remains explicit. Consequently:

g9≤4 or g9=9 or10≤g9≤13 or g9=18.

No complete SourceGuard condition is replaced by only this scalar list; GuardedRColumn9 itself is retained.

## Q8 correlation and a strict next-mode exclusion

In the old q8=0 mode, the true Q cell gives either
q9=h9 with αq10=βq9=0,
or q9=h9+9 with αq10=βq9=1.

In the old q8=9 mode, its actual αq9=βq8=βq9=1 gives q9=h9+9 and αq10=1. The SAME V cell has αv9=0 and βv9=1. Its backward recurrence forces v9≥9; v9=9 gives q9=9, while v9≥10 gives q9=2v9−20+βv10≤17. Thus this mode cannot repeat q9=18. The actual upper bound is q9≤17, hence h9≤8.

If this q8=9 mode is followed by g9=0, the preceding h9=4-or9 split reduces to h9=4, p9=9 and q9=13. The exact V, U and R cells successively force:
v9=16, αv10=βv10=1;
u9=7, αu10=0, βu10=1;
r9=13, αr10=βr10=1.
Also αh10=βh10=0 and βp10=1. These are correlated consequences on the original rows, not an independently selected fixture.

## Exact immediate-return data

For g9≥10, the H/P equations above force αh10=0 and the following complete alternatives:

| g9 | h9 | p9 | βh10 | βp10 |
|---|---|---|---|---|
|10|6|14|1|1|
|11 or12|7|15|0|g9−11|
|13|7|16|1|0|
|18|8|18|1|1|

The proof splits symbolically on h9=6,7,8 after deriving6≤h9≤8; no carry table, prefix enumeration or computational search is executed. Both Q8 modes remain linked through their original Q equation.

For the SAME supplied FirstGReturn at returnIndex, immediate returnIndex=9 is equivalent to g9≥10. The forward implication is its retained high-coefficient field. For the reverse, any later return would force αg10=0 through its original before-return clause, contradicting the actual αg10=1.

Thus the same immediate return is equivalent to g9 in {10,11,12,13,18}, and equivalently to
(h9=6 and βp10=1) or h9=7 or h9=8.

In the q8=9 mode this is equivalently
(q9=15 and βp10=1) or q9=16 or q9=17.

A non-immediate supplied return is equivalent to g9≤4 or g9=9 and has returnIndex≥10. No new least return is chosen.

## Preservation and remaining obligation

The entire prior result remains first, including both older B7 families, the true unfixed reflected E2 cut8, the exact first exit k5, all prior nine states, and the full supplied PostReturn record. Applying the new universal return clause to that record's FirstGReturn component does not alter its return index or any subsequent endpoint/center data.

Immediate return9 is inside W because9<W was derived. Delayed returns retain the original terminal possibility returnIndex=W and all remaining center alternatives. The q6=17 arm is not excluded. A later step must constrain one of the surviving delayed states or its later complete-guard continuation; neither a whole-word realization nor an actual196 occurrence follows from this local necessity theorem.

Native/host/provider/ref/enumeration actions:0.

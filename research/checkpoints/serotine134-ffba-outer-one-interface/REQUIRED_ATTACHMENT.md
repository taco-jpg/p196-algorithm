# FFBA phase words do not currently attach to the outer-one theorem

**Interface result: blocked by the missing SAME original196 outer-coordinate attachment.** No K2 or K3 branch is excluded by this audit. No Lean wrapper was added because the required attachment is absent from the inspected callers, 和 the existing fixture construction places the cap at a positive interior offset.

## Exact current branches

| Branch | Exact source | SAME phase42 word | Public hypotheses |
|---|---|---|---|
| K2 | [37a08100 source](https://github.com/taco-jpg/p196-algorithm/blob/00239ac40ef60b6858b9a4366e29d83d166a9c81/research/checkpoints/ffba-left-tail-verified52/phase43-two-sources-20261223/RootEightPhaseFortyThreeTwoSources.lean) | `Q 42 = 1 :: 10 :: N` | `ReturningLeftCap 0 Q`, phase37 second6, phase39 second5-or6, phase43 second2 |
| K3 | [8d075063 refinement](https://github.com/taco-jpg/p196-algorithm/blob/a5a13550bea40160e9523619132020bbece50b73/research/checkpoints/ffba-left-tail-verified52/phase43-three-refinement-source-20261223/RootEightPhaseFortyThreeThreeRefinement.lean) | `Q 42 = 1 :: 11 :: N` | The same returning-cap/earlier guards, phase43 second3 |

The K3 parent at `8aac813f` supplies the prior source relation; the actual earlier-word refinement is `a5a13550`. The assigning root corrected the older “zero/two/fourteen” breadcrumb as unverified. No separate source or branch was inferred from it.

Current issue505 assigns K2/K6 continuation to FFBA Tail, K3 later correlations 和 phase51–53 to Cap, K5 compatibility to Environment, 和 original native work to FFBA Root. This audit changes none of those assignments. The saved observation contains four selected ownership excerpts plus the digests of their complete observed bodies.

## What `ReturningLeftCap` means

The [actual definition](https://github.com/taco-jpg/p196-algorithm/blob/00239ac40ef60b6858b9a4366e29d83d166a9c81/research/checkpoints/ffba-left-tail-verified52/phase43-two-sources-20261223/support/P196/UniformCapAccounting/LeftPhase.lean) is a loop of 228 `leftCapStep` relations. Each step checks the local raw window on

```lean
Q ++ [uniformValue t r, uniformValue t r]
```

against the similarly collared target. `leftFrame` keeps the original left port but replaces the opposite port by uniform data. The predicate contains no `Canonical (orbit 196 tau) d W` premise, no original196 time, 和 no equality to a complete canonical folded row.

The word “actual” in `TwoActualTrace` or `ThreeActualTrace` correctly means that all words 和 carry outlets come from the SAME supplied cap trace. It does not introduce original196 membership or identify the cap head with global column0.

## The coordinate offset is explicit

The [assembly theorem](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/N76AssemblyMod11/Core.lean) states

```lean
word p Q a k =
  PaperMod11.folded (leftWord p a ++ Q ++ rightWord p k) p.C
```

with

```lean
leftWord p a = p.B ++ rp p.U a ++ p.left
```

The existing `LatticeBand.length_rp` theorem gives `(rp U a).length = U.length*a`; its actual source was read 和 hash-bound without replay.

The [cap gluing](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/UniformCapGluing/First228.lean) inserts the left cap at the beginning of the seam, followed by a uniform middle 和 a right cap. The seam itself still follows `leftWord`.

For phase42, the literal [fixture data](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/N76AssemblyMod11/Data.lean) give a 39-cell fixed root, a 20-cell repeated band, displacement `42*10/76 = 5`, 和 the five-cell fixed prefix `[6,3,9,11,5]`. Thus the cap starts at raw fixture offset

```text
39 + 20*a + 5 = 44 + 20*a
```

which is at least84 under the fixture caller's `2 <= a`. The assembled raw word begins with17 at this phase, while the interior cap begins with1. This is a source-level list-geometry fact. It does not silently identify the raw assembled word with canonical original196 columns.

## Why the reported transition is consistent locally

The [existing aligned API](https://github.com/taco-jpg/p196-algorithm/blob/00239ac40ef60b6858b9a4366e29d83d166a9c81/research/checkpoints/ffba-left-tail-verified52/phase43-two-sources-20261223/support/P196/N152CarrySeparation/NeutralRunInverse.lean) is

```lean
aligned (a :: A) l h =
  ((a+l)%10 + (a+exitCarry A.reverse h)%10) ::
    aligned A ((a+l)/10) h
```

K3 uses `aligned (11::5::A) 0 1`, with `exitCarry A.reverse 1=1`, 和 `aligned (10::5::C) 1 1`, with `exitCarry C.reverse 1=0`. These give the recorded local prefixes `[2,12]` 和 `[1,11]`. Both summands at a local aligned position use that position's coefficient. The whole-row overflow formula instead shifts the reflected operand by one index. Applying that different formula to the cap head would discard the existing coordinate geometry 和 inlet hypotheses.

This audit reads those existing equations; it performs no scalar enumeration or accepted proof replay.

## The exact missing interface

The current [Global theorem](https://github.com/taco-jpg/p196-algorithm/blob/11b45a39ac476ffb78569d2365d3e82d25ac0bd6/research/checkpoints/serotine95-actual196-outer-one-global/sources/Actual196OuterOneGlobal.lean.txt) already derives `4 <= W` from canonical original196 membership 和 outer coefficient1. A new width hypothesis is unnecessary.

The needed attachment is the following **specification**, under the existing original196 branch's genuine witnesses:

```lean
hc : Canonical (orbit 196 tau) d W
h0 : columnSum d W 0 = (Q 42).headD 0
h1 : columnSum d W 1 = (Q 42).tail.headD 0
h2 : columnSum d W 2 = (Q 42).tail.tail.headD 0
```

K3 needs only `hc,h0,h1`; K2's third-cell filter also needs `h2`. These are obligations, not added premises of a newly claimed FFBA theorem. A statement at `offset+i`, with positive offset, does not supply them.

If a correct index-zero attachment is later produced, K3's second11 contradicts the Global bound second<=10. K2's second10 forces third>=8; among the currently stated six K2 rows this retains only the two rows with `N.head=9`. Neither consequence is presently an established FFBA exclusion.

Finally, [`lychrel_of_caps`](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/UniformCapGluing/First228.lean) is conditional on a genuine pair of returning caps 和 concludes a property of a constructed `N76CycleLift.seed`. It supplies neither that cap pair nor equality to original196. Even an arbitrary positive canonical realization would not close this membership gap.

## Verification 和 limits

The accompanying executable source-interface checker records **55 passing checks, zero failures**: 16 full source identities, exact caller/definition bindings, 和 one fixed phase42 literal-data projection. The OuterOne/Global mathematical source reviews are reused unchanged; no new mathematical acceptance is claimed. No native execution, original log/artifact request, binary read, scalar/graph search, gate change, or external issue message occurred.

A useful continuation must first name the actual original196 row, its correct offset, 和 its true carry ports. If the coefficient remains interior, the required theorem must retain that interior boundary data. The outermost theorem cannot be transplanted by renaming the cap head.

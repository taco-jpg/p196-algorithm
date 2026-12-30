# N76PhaseFourEntry: three original edges from phase4 through phase6

**LEAN-VERIFIED:** 10 new modules /22 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

For every bounded coefficient list `P` and parameters `q,r,s ≤ 1`, this result constructs three consecutive acceptances by the original decimal `localEdge` checker at phases4,5,6. The target of each edge is literally the next edge's source. When `P.length = 6`, all four complete words have width18. The construction derives every normalization carry from its full source list.

The main endpoints are `three_original_entries` and `four_entry_words_width18` in [PhaseFourAssembly.lean](../../../lean/P196/Boundaries/Seam76/PhaseFourEntry/PhaseFourAssembly.lean). Their namespace remains `N76FlexibleCaps.PhaseFourEntry`. This result supplies a finite original-checker entry segment; it makes no claim about the ordinary reverse-add orbit of196.

## Complete words and parameter scope

Write `V = fourthMiddle q r P`, where the middle is the exact paired-digit list

```text
zipWith (+)
  (norm10(P,0).digits ++ [norm10(P,0).exit])
  ((2-q+norm10(P.reverse,r).exit) :: norm10(P.reverse,r).digits.reverse).
```

The four words are:

| Position | Complete coefficient word |
|---|---|
| Phase4 source | `[2,2,8+q,2-q] ++ P ++ [10*r,7,3,7,15,9,5,1+9*s]` |
| Phase5 source | `flexiblePredecessor q (resetCoreWith (7+r) V)` |
| Phase6 source | `flexibleSource (2*q+1) (mixedOne (resetCoreWith (7+r) V))` |
| Phase7 word | `incomingTail 16 5 (((10+2*q) :: attainedWord q (7+r) V) ++ [10,4])` |

Here `resetCoreWith a V = 10 :: (V ++ [a,10,10])`; the imported `incomingTail 16 5 K` notation denotes the complete word `[8,16] ++ K ++ [5]`. `fourth_middle_summary` proves that `V` has length `P.length+1` and every coefficient is at most18. The natural-number subtractions `2-q` and `1-s` are controlled by the explicit parameter bounds.

The last word's core begins `10+2*q`, hence10 or12 in this three-edge family. It does not provide the separate leading11 positive construction. No acceptance at phase7 or later is asserted here.

## Actual phase4 normalization and the retained border

[PhaseFourSupply.lean](../../../lean/P196/Boundaries/Seam76/PhaseFourEntry/PhaseFourSupply.lean) proves the original phase4 edge directly. Let `c = norm10(P,0).exit` and `e = norm10(P.reverse,r).exit`. The complete low normalization at its actual inlet0 has digits

```text
[2,2,8+q,2-q] ++ norm10(P,0).digits
  ++ [c,7+r,3,7,5,0,6,1-s]
```

with whole exit `s`. The complete reverse high normalization at its actual inlet0 has digits

```text
[1-s,5+s,9,5,8,3,7,0] ++ norm10(P.reverse,r).digits
  ++ [2-q+e,8+q,2,2]
```

with whole exit0. The checked frame gives `lowHead(s)=[4+s]`, `highLeft(0)=[1]`, an empty high-right border, an empty target-left border, and target-right border `[5]`. Both actual low exits0/1 satisfy the original suffix guard, and high exit0 satisfies its prefix guard.

The full window identity is

```text
middleWindow 4 (fourthSource q r s P)
  = flexiblePredecessor q (resetCoreWith (7+r) V) ++ [5].
```

The final5 is the discarded original border and remains in the proof. All terms containing `s` cancel in the complete target. Thus the two terminal representatives1 and 10 enter the same phase5 word while using their own actual low exits.

## Attained reset ports and shared successors

[FlexibleReset.lean](../../../lean/P196/Boundaries/Seam76/PhaseFourEntry/FlexibleReset.lean) proves a wider reset interface for `a≤8`: both actual inlet1 normalizations of `resetCoreWith a V` exit1, and its exact paired word has the form `D ++ [1,2]`. The final paired coefficients come from the actual low suffix `[a+c,0,1]` and reverse high prefix `[1,1,a+1]`; the preceding paired coefficient is `2*a+1+c`.

[FlexiblePorts.lean](../../../lean/P196/Boundaries/Seam76/PhaseFourEntry/FlexiblePorts.lean) transports that attained `[1,2]` suffix through the variable-left `innerWith` interface. The resulting `attainedWord` ends `B ++ [3,9]`, is bounded, and has length `V.length+5`. It also proves the actual exit

```text
norm10((10+2*q) :: attainedWord q a V, 1).exit = 0.
```

For the wider range `q≤3,a≤8`, `two_flexible_original_entries` gives the exact original5/6 checks. The three-edge theorem specializes `a=7+r` and `q≤1`, uses the same `V` throughout, and prepends the independently proved phase4 edge. No equality of merely selected coordinates substitutes for equality of complete words.

## Reuse and module boundary

The first six modules retain the earlier fixed-left/reset calculations and their variable original5/6 interfaces. They are credited dependencies; the generalized reset, attained ports, and original4/5/6 composition are the main result. Published [HighPorts.lean](../../../lean/P196/Boundaries/Seam76/TenEdgeChain/HighPorts.lean), committed in `7fe3c5dbf833f9018f0013d3ec7a0abe5d5f925a`, remains an external import. Its source body is unchanged and is not copied into this package.

| Modules | Role | Exported endpoints |
|---|---|---:|
| `LeftVariant`, `LeftSupply`, `LeftReset`, `LeftPorts` | Earlier fixed-prefix supply/reset calculations | 9 |
| `FlexibleLeftEntry`, `FlexibleLeftSupply` | Variable original6 left border and original5 supply | 3 |
| `FlexibleReset`, `FlexiblePorts` | Attained variable reset ports and shared original5/6 words | 6 |
| `PhaseFourSupply`, `PhaseFourAssembly` | Full original4 window and three-edge composition | 4 |

The registry contains exactly these ten modules and 22 endpoints. Its sole root is `P196.Boundaries.Seam76.PhaseFourEntry.PhaseFourAssembly`; that root reaches the exact ten-module closure. Publication changes ten import lines only, preserving every namespace, definition, proof body, and endpoint name.

## Verification record and limits

The ten final sources have20 source-matched successful checks: one Lean4.19.0 compilation and one official kernel replay per module. All22 printed endpoint axiom lists contain only `propext` and `Quot.sound`. The original successful checks total24.332695s wall time and 21.202300s CPU time, with maximum488452KiB RSS. Each check used one CPU,8GiB, and 1200s CPU/wall bounds. The checker commit is `e11f65c651edd58d68ba260015d2bfde5102cd7f`.

The audit preserves three failed elaborations: one early `LeftVariant` simplification, one `LeftReset` arithmetic rewrite, and the first `PhaseFourSupply` simplification. Their failed snapshots/logs are excluded from successful proof evidence. Independent semantic reviews cover the six earlier modules and the four new extension modules separately; the frozen publication bundle binds both reviews, all successful receipts, all failures, and exact source hashes. Packaging launches no proof run or numerical query. The canonical public gate has now passed; its exact receipt is recorded below.

The proved segment has three edges and four words. It does not assert a phase3 predecessor, a phase3 composition, original7 continuation, entry to a prescribed leading11 block, a closed76/228 seam, an all-time decimal family, ordinary196 orbit membership, or a decision of P196.

## Original repository gate

`python3 tools/verify.py --changed b4d25714d85c2a4c2d3cd179afe1d81729fbbc2c` passed: 10 builds/10 fresh official kernel replays/22 audits;60.054409seconds wall,58.786831seconds CPU,501004KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.

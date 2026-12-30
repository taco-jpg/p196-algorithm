# Seven original edges and the attained phase12 limit

**LEAN-VERIFIED:** 8 new modules /18 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

For every bounded finite wordU, this package gives seven connected original physical transitions at phases5–11. WhenU has length10, all eight words have width18. The exact last word is also proved unable to pass the original phase12 checker for any target. This is a constructive finite family with a proved limit on its own continuation.

The result differs from the earlier terminal5/middle-ending1 family, which fails at phase11. Here the phase7 target has terminal7 and a middle ending3; the actual phase5–6 predecessor comes from the separate [N76AdjustableEntry](adjustable-phase5-6-entry.md) package. Other cap choices, other source refinements, and the unrestricted N228 problem are outside the obstruction.

## The complete attained chain

[SevenEdges](../../../lean/P196/Boundaries/Seam76/SevenEdgeLimit/SevenEdges.lean) defines every word directly. Set

```lean
A := entryMiddle U
K := A ++ [3]
Q9 := tailTenOut (tailOutCore 16 7 K)
Q10 := oddNineOut Q9
Q11 := nextSeam 10 Q10
```

Its complete chain is:

| Phase | `chainWord U phase` |
|---|---|
| 5 | `predecessor 1 (resetMiddle (10 :: U))` |
| 6 | `word 7 1 8 3 4 (entryPrefix U ++ [0])` |
| 7 | `incomingTail 16 7 K` |
| 8 | `tailOut 16 7 K` |
| 9 | `Q9` |
| 10 | `Q10` |
| 11 | `Q11` |
| 12 | `oddNineOut Q11` |

The public endpoint `seven_original_edges` proves

```lean
∀ t, 5 ≤ t → t ≤ 11 →
  mwedgeOK 10 (localEdge t (chainWord U t) (chainWord U (t+1))) = true
```

Its only source assumption is that every coefficient ofU is at most18. The imported entry theorem supplies both earlier edges and the actual ports of this sameA:

```lean
(norm 10 A 1).2 = 0
(norm 10 (A ++ [3]).reverse 0).2 = 1
```

Those ports are derived from the explicit predecessor. They are not additional existence assumptions in the seven-edge theorem. `eight_words_width18` proves all eight lengths18 whenU.length10, using the imported entry widths and actual accepted-edge width preservation.

## How the terminal7 branch reaches phase11

[PhaseNineAdjustable](../../../lean/P196/Boundaries/Seam76/SevenEdgeLimit/PhaseNineAdjustable.lean) extends the prior terminal5 calculation to5≤z≤7. Its exact next source has shape

```lean
(11 + actualHighCarry) :: (D ++ [2*z + actualLowCarry - 8])
```

with boundedD. The subtraction is justified by the stated lower bound onz. All carries are actual normalization results; no independently selected bit is inserted.

ForK=A++[3] with the first actual port above, [PhaseTenTailSeven](../../../lean/P196/Boundaries/Seam76/SevenEdgeLimit/PhaseTenTailSeven.lean) retains the successive terminal information: the phase7 core ends `[6,14]`, the phase9 source ends `[11,6]`, and the full phase10 source ends `[x,13]` with2≤x≤3.

[PhaseTenPair13](../../../lean/P196/Boundaries/Seam76/SevenEdgeLimit/PhaseTenPair13.lean) accepts the original phase10 source `h::P++[x,13]` for5≤h≤6,2≤x≤3, and boundedP. Its actual low exit is1 and high exit0. The complete window is `(h+6)::D++[x+4,5]`: the retained final coefficient is6 or7, and the discarded right border is5.

[TailSevenAssembly](../../../lean/P196/Boundaries/Seam76/SevenEdgeLimit/TailSevenAssembly.lean) uses the second actual input port to prove the phase9 head12, then the required phase10 head5 or6. Its proof handles a potentially empty prefix explicitly. Thus the exact actual phase11 source has head11 or12, bounded interior, and terminal6 or7, while preserving the original phase10 acceptance and exact `nextSeam` equality.

## Reusing the original checker at phase11

[PhaseNineEleven](../../../lean/P196/Boundaries/Seam76/SevenEdgeLimit/PhaseNineEleven.lean) proves equality of the complete actual frames9 and 11 from the earlier checked frame table. Consequently every accepted original phase9 edge transfers to phase11 with exactly the same full source and target. There is no width premise. The complete window, actual low/high normalizations, cuts, suffixes, and both borders remain equal.

This fixed checker transport lets [TailSevenToEleven](../../../lean/P196/Boundaries/Seam76/SevenEdgeLimit/TailSevenToEleven.lean) apply the existing head/tail normalization theorem to the actual phase11 word just constructed. It does not skip an ordinary step or replace a trajectory source. The resulting five original checks at phases7–11 share precisely the same complete intermediate words, ending in `oddNineOut Q11`.

## Why this exact continuation stops at phase12

[PhaseTwelveBarrier](../../../lean/P196/Boundaries/Seam76/SevenEdgeLimit/PhaseTwelveBarrier.lean) proves that an original phase12 source with final coefficienty in12..15 cannot be accepted for any target. Required source bounds are derived from hypothetical original acceptance itself. The actual low exit is1, and the last full window coefficient is

```lean
1 + (y + 1) % 10
```

It lies in4..7, while the original right border requires2. Equal normalized lengths and the actual high border justify comparing the final coordinate.

The exact `oddNineOut Q11` ends in `2*z+actualCarry` with6≤z≤7, hence12..15. Therefore `next_phase12_impossible` proves

```lean
mwedgeOK 10 (localEdge 12 (chainWord U 12) Z) ≠ true
```

for every boundedU and every targetZ. No alternative last word, target bound, or future acceptance premise is used. Seven original edges remain valid; this particular attained family cannot supply an eighth edge at phase12. No exclusion of arbitrary cap families follows.

## Source preservation, verification, and attribution

| New module | Audited endpoints |
|---|---:|
| `PhaseNineAdjustable` | 2 |
| `PhaseTenTailSeven` | 1 |
| `PhaseTenPair13` | 1 |
| `TailSevenAssembly` | 2 |
| `PhaseTwelveBarrier` | 2 |
| `TailSevenToEleven` | 4 |
| `PhaseNineEleven` | 3 |
| `SevenEdges` | 3 |

All eight final sources passed Lean4.19.0 compilation and official lean4checker replay. The16 successful checks took16.044760 seconds wall and 15.834346 seconds CPU in aggregate, with peak RSS469756KiB under the established one-CPU/8GiB/1200-second limits.

`actual_frame9_eq11` is axiom-free. The remaining endpoint audits use only standard `propext`, `Quot.sound`, and, at nine endpoints, `Classical.choice`. In particular the assembly, phase11 continuation, and full seven-edge composition retain their actual recorded `Classical.choice` dependency.

Four failed invocations remain separate from successful evidence: the initial PhaseTenPair13 and PhaseTwelveBarrier compilations, plus the first SevenEdges compilation and its premature replay without the required object. No failed or incomplete invocation is presented as a replay success.

The earlier adjustable-entry source, terminal5 arithmetic, original normalization bounds, full-window equivalence, frame table, and width preservation are credited. The phase9 formula extends the retained terminal5 proof; the phase11 helper reuses the original phase9 theorem without repeating its normalization argument or running a frame census.

Only ten import lines are relocated. Every proof body and namespace remains unchanged. `SevenEdges` is the single registry root with exact eight-module closure. External dependencies are `N76AdjustableEntry.EntryPorts`, `N76FiveEdgeLimit.PhaseTen`, and `N76TailFiveChain.PhaseNine`; those sources are not copied. The repository gate must resolve the separate adjustable-entry publication before this package is staged.

No numerical solver, frozen-input mutation, closed seam cycle, all-time decimal witness, ordinary196 entry, or decision of the196 conjecture is supplied. Further source refinements remain separate work.

## Original repository gate

`python3 tools/verify.py --changed 0f2cbe223cc1bc027ee3b3c09d96e8d275bafadf` passed: 8 builds/8 fresh official kernel replays/18 audits;61.385564seconds wall,60.647719seconds CPU,484268KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.

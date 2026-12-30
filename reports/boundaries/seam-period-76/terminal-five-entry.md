# An attained terminal5 entry with the actual prefix port

**LEAN-VERIFIED:** 3 new modules /10 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

For every bounded finite wordV, this package constructs two matching original physical transitions at phases5 and 6. Their exact phase7 target is `incomingTail 16 5 ((10 :: entryWord V) ++ [10,4])`. The same attained entryWord ends8 and supplies the actual normalization exit needed by the separate terminal5 forward family. V.length8 gives three width18 seam words. These are raw coefficient words; local physical entry supplies no ordinary196 entry.

## The complete phase6 predecessor

[TerminalFiveEntry](../../../lean/P196/Boundaries/Seam76/TerminalFiveEntry/TerminalFiveEntry.lean) defines `source T := word 7 1 8 1 4 ((1 :: T) ++ [7,3])`. Its `inner T` is the complete zip of `norm(T,0).digits++[7+c]` with `(1+e)::norm(T.reverse,0).digits.reverse`, wherec and e are the actual carries. For boundedT, inner is bounded by18 and has lengthT.length+1.

The actual middle low normalization begins2 and ends `[7+c,3]`, with exit0. Its reversed normalization begins `[3,7]` and ends `[1+e]`, also with exit0. Both whole-source ports are retained. The full original phase6 window is

```lean
[8,16,10] ++ (inner T ++ [10,4,5,5])
```

The first final5 belongs to the target; the second is the original discarded right border. `phase6_entry` proves original acceptance to exactly `incomingTail 16 5 ((10 :: inner T) ++ [10,4])`.

## An original phase5 supply

[PhaseFiveSupply](../../../lean/P196/Boundaries/Seam76/TerminalFiveEntry/PhaseFiveSupply.lean) defines

```lean
mixed R := List.zipWith (·+·) (norm 10 R 0).1 (norm 10 R.reverse 1).1.reverse
supply R := 0 :: (R ++ [13,11])
resetCore V := 10 :: (V ++ [0,0])
```

`mixed_summary` proves lengthR.length and coefficient bounds18 for arbitraryR, since both summands are actual normalization digits. The general supply theorem separately requires boundedR and actual exits `norm(R,0).exit0` and `norm(R.reverse,1).exit1`.

Under those hypotheses, supply has low digits `0::norm(R,0).digits++[3,2]`, exit1, and reversed digits `[1,4]++norm(R.reverse,1).digits++[1]`, exit0. Its complete pairMiddle is `(1::mixed R)++[7,3]`. The imported original `phase5_entry` theorem therefore gives exactly `source(mixed R)` as its target.

For every boundedV, resetCore derives both required ports. The leading10 fixes the actual reverse carry, while the two zeros fix the forward exit. The full mixed word is `D++[1]` with boundedD and lengthV.length+3. No free-port assumption remains in `phase5_reset_entry`.

## The attained word supplies the actual prefix condition

[TerminalFivePorts](../../../lean/P196/Boundaries/Seam76/TerminalFiveEntry/TerminalFivePorts.lean) proves `inner(D++[1])=B++[8]` for boundedD. Thus

```lean
entryWord V := inner (mixed (resetCore V))
```

is bounded, has lengthV.length+4, ends8, and satisfies the actual full-prefix condition

```lean
(norm 10 (10 :: entryWord V) 1).2 = 0
```

The initial10 emits carry1 into the bounded remainder; the final8 forces the final exit0. This port belongs to the same complete word in the accepted transitions.

| Phase | Source | Target |
|---|---|---|
| 5 | `predecessor 0 (supply (resetCore V))` | `source (mixed (resetCore V))` |
| 6 | That complete phase5 target | `incomingTail 16 5 ((10 :: entryWord V) ++ [10,4])` |

The first source expands to `[3,9,0,10]++V++[0,0,13,11,0,2]`. ForV.length8 it has width18. `entry_width18` propagates that width through both actual original acceptances; entryWord then has length12. Later forward transitions remain separate results.

## Verification and attribution

The module endpoint counts are TerminalFiveEntry2, PhaseFiveSupply4, and TerminalFivePorts4. All three first compilations and first official lean4checker replays passed under Lean4.19.0:5.702835s wall,5.654564s CPU, peak457448KiB, oneCPU/8GiB/1200s limits. All ten endpoints use only standard `propext` and `Quot.sound`. This three-module freeze has no failed attempts.

The original phase5_entry, flexible low/high normalization, digit/carry bounds, append law, frame6 certificate, and accepted width equality are reused. The new content is the exact `[13,11]` supply/reset, attained terminal5 predecessor, and actual shared prefix port. The earlier terminal7 sources remain unchanged.

Only three import lines are relocated. Every proof body and namespace is unchanged. The sole external dependency is `P196.Boundaries.Seam76.AdjustableEntry.PhaseSixAdjustable`; it is not copied. `TerminalFivePorts` is the single registry root with exact three-module closure. Later HighTailEntry work is excluded.

No numerical solver, model/input mutation, source return, closed cycle, all-time decimal witness, ordinary196 entry, or decision of the196 conjecture is supplied.

## Original repository gate

`python3 tools/verify.py --changed c71a9e222b9a377c81c91db3ace58b1563fe742d` passed: 3 builds/3 fresh official kernel replays/10 audits;48.761834seconds wall,47.995759seconds CPU,474196KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.

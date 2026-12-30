# An adjustable original phase5–6 entry with actual terminal7 ports

**LEAN-VERIFIED:** 3 new modules /10 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

For every bounded finite wordU, this package constructs two matching original physical transitions at phases5 and 6. The phase7 target is exactly `incomingTail 16 7 (entryMiddle U ++ [3])`, and the same constructed middle satisfies the two actual normalization ports needed by the separate terminal7 continuation. WhenU has length10, all three words have width18.

The word “entry” means a local physical predecessor. No relationship with the ordinary orbit of196 is asserted. All source coefficients are bounded by18; these lists are raw coefficient words rather than canonical decimal digit strings.

## An original phase5 predecessor

[PhaseFiveEntry](../../../lean/P196/Boundaries/Seam76/AdjustableEntry/PhaseFiveEntry.lean) defines

```lean
predecessor w R := [3,9] ++ (R ++ [w,2])
```

For w≤3 and boundedR, the general `phase5_entry` theorem uses the actual middle normalization exits: low1 and high0. These determine both whole-source exits as0. The complete actual physical window is

```lean
[7,18] ++ (pairMiddle R ++ [2*w+1,4,10])
```

The final10 is the original discarded right border. The retained full target is the corresponding `word 7 1 8 (2*w+1) 4 (pairMiddle R)`; no border coefficient is omitted from the acceptance argument.

The explicit reset

```lean
resetMiddle T := [0] ++ (T ++ [0,10])
```

supplies both middle exits for every boundedT. Its actual `pairMiddle` is exactly `resetTarget T ++ [0]`, with bounded resetTarget and length `T.length+2`. Thus `phase5_reset_entry` has no freely selected carry or separately assumed accepted edge. The four values w0..3 give inner values1,3,5,7 at this phase only; they are not all claimed to continue through later phases.

## An adjustable exact phase6 bridge

[PhaseSixAdjustable](../../../lean/P196/Boundaries/Seam76/AdjustableEntry/PhaseSixAdjustable.lean) generalizes the earlier trailing-zero phase6 connector. For boundedP and v≤8, its source is

```lean
word 7 1 8 v 4 (P ++ [0])
```

The whole original window is

```lean
[8,16] ++ (bridgeMiddle P ++ [v,v+4,5])
```

The retained coefficientsv and v+4 and the final discarded5 are all explicit. `bridgeMiddle P` is the complete zip of actual low digits with the shifted actual reversed high digits, including the actual carries. It is bounded and has length `P.length+1`.

The original accepted target is precisely `incomingTail 16 (v+4) (bridgeMiddle P ++ [v])`. This proves an original phase6 transition for everyv≤8. Later acceptance is separate; the subsequent port construction selects v3, giving terminal7.

## The same middle supplies both required ports

[EntryPorts](../../../lean/P196/Boundaries/Seam76/AdjustableEntry/EntryPorts.lean) sets

```lean
entryPrefix U := resetTarget (10 :: U)
entryMiddle U := bridgeMiddle (entryPrefix U)
```

The leading raw coefficient10 fixes the relevant actual reverse carry. The resulting middle is exactly `10 :: (B ++ [z])` for boundedB and 1≤z≤2. The small actual final coefficient gives low exit0; the actual leading10 gives the required reversed exit1. The two simultaneous statements concern the same complete list:

```lean
(norm 10 (entryMiddle U) 1).2 = 0
(norm 10 (entryMiddle U ++ [3]).reverse 0).2 = 1
```

`reset_bridge_ports` also gives its exact length `U.length+4` and all coefficient bounds. No independent port assignment is introduced.

`two_original_entries` connects these exact words:

| Phase | Source | Target |
|---|---|---|
| 5 | `predecessor 1 (resetMiddle (10 :: U))` | `word 7 1 8 3 4 (entryPrefix U ++ [0])` |
| 6 | That complete phase5 target | `incomingTail 16 7 (entryMiddle U ++ [3])` |

Both checks use the unchanged original `mwedgeOK 10 (localEdge ...)` predicate. `two_entries_width18` proves all three widths18 whenU.length10 by the actual accepted-edge width equality.

## Verification and attribution

The three source-matched private compilations and three official lean4checker replays passed under Lean4.19.0. They took6.637190 seconds wall and 6.546965 seconds CPU in aggregate, with peak RSS458948KiB under the established one-CPU/8GiB/1200-second limits. All ten printed endpoints use only standard `propext` and `Quot.sound`. Two failed earlier elaborations, PhaseFiveEntry attempt01 and EntryPorts attempt01, remain separate from the final successful sources.

The original frames, complete-window equivalence, normalization digit/carry bounds, append law, and accepted width equality are existing infrastructure. The adjustable phase6 bridge generalizes the previously proved trailing-zero construction; its earlier special case and inherited arithmetic are credited. The package imports the published `N76FlexibleCapChain.FlexibleNorm` and `N76TailFiveChain.PhaseSevenTail` interfaces without copying them.

Every proof body and namespace is unchanged. Four import lines are relocated; `EntryPorts` is the single registry root with exact three-module closure. The terminal7 continuation and the later full seven-edge composition are separate results. No solver, numerical input mutation, all-time family, closed seam cycle, decimal Lychrel witness, or decision of the196 conjecture is supplied here.

## Original repository gate

`python3 tools/verify.py --changed 5d32c61276c34c81f4a4a8a950ca37b1c6a1ea96` passed: 3 builds/3 fresh official kernel replays/10 audits;61.030938seconds wall,60.329619seconds CPU,474448KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.

# Ten connected original transitions from an attained terminal5 entry

**LEAN-VERIFIED:** 16 new modules /34 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

For every finite list `V : List Nat` with all coefficients at most18, this package constructs one indexed list of complete seam words satisfying the original decimal checker at every phase from5 through14. When `V.length = 7`, all eleven words at phases5 through15 have length18. The first word is explicitly

```lean
[3,9,0,10] ++ V ++ [0,10,10,13,5,15,6]
```

The construction derives the actual normalization ports from this word. No edge acceptance or independently assigned carry is a premise. These are raw pair-coefficient seam words; the result establishes a finite physical chain. It supplies no ordinary196 orbit entry or closed return.

## The indexed endpoints

[TenEdges](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/TenEdges.lean) defines `chainWord V t` using the complete entry words and deterministic successors. Its two public statements are

```lean
ten_original_edges (V : List Nat) (hV : ∀ x ∈ V, x ≤ 18) :
  ∀ t, 5 ≤ t → t ≤ 14 →
    mwedgeOK 10
      (localEdge t (chainWord V t) (chainWord V (t + 1))) = true

eleven_words_width18 (V : List Nat) (hV : ∀ x ∈ V, x ≤ 18)
    (hlen : V.length = 7) :
  ∀ t, 5 ≤ t → t ≤ 15 → (chainWord V t).length = 18
```

The range endpoints matter: the last proved edge is phase14, whose target is the phase15 word. No phase15 edge is claimed. The definition's empty default outside phases5–15 is outside both theorem ranges.

## An attained entry with the required suffix

[HighTailEntry](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/HighTailEntry.lean) provides a second original phase6 source for the existing complete terminal5 target:

```lean
highSource T := [7,18,1] ++ (T ++ [7,12,10,13])
```

Its actual low exit is1 and its actual high exit is0. The full phase6 window is

```lean
[8,16,10] ++ inner T ++ [10,4,5,5]
```

One terminal5 belongs to the target; the other is the discarded original right border. Both remain in the calculation. The target is exactly `incomingTail 16 5 ((10 :: inner T) ++ [10,4])`.

[HighSupply](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/HighSupply.lean) constructs the preceding original phase5 source

```lean
highPredecessor R := [3,9,0] ++ (R ++ [13,5,15,6])
```

under actual internal ports `norm(R,0).exit = 1` and `norm(R.reverse,1).exit = 1`. Its whole-source exits are both0 at the original phase5 inlets. Its complete window is `highSource (mixed R) ++ [10]`, retaining discarded10.

[HighReset](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/HighReset.lean) discharges both internal-port conditions using

```lean
highResetCore V := 10 :: (V ++ [0,10,10])
```

For boundedV, the complete `mixed (highResetCore V)` ends `[1,2]`. [HighPorts](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/HighPorts.lean) proves that the existing shifted `inner` map takes this exact word to

```lean
highEntryWord V = B ++ [3,9]
```

for a boundedB. The same highEntryWord has length `V.length + 5` and satisfies `(norm 10 (10 :: highEntryWord V) 1).2 = 0`: coefficient3 resets any incoming binary carry before coefficient9. The two accepted original transitions use precisely this attained word. At `V.length = 7`, its length is12, so the exact decomposition forces `B.length = 10`.

## The forward terminal5 repair

The forward baseline begins with

```lean
incomingTail 16 5 ((10 :: U) ++ [10,4])
```

for arbitrary boundedU. [TailFiveTenFourSuffix](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/TailFiveTenFourSuffix.lean) retains its actual phase10 suffix `[r,1,4]`, with `r ≤ 3`. [PhaseTenTailFiveRepair](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/PhaseTenTailFiveRepair.lean) reuses the existing generic phase10 terminal4 acceptance and proves the complete successor's suffix `[r+1,5]`. [TailFiveRepairAssembly](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/TailFiveRepairAssembly.lean) connects original phases7–12 using the existing phase11 frame transport and phase12 terminal10 theorem.

This differs from the earlier terminal5/middle1 branch that failed at its next edge. The new middle suffix `[10,4]` changes the actual complete successor, while every earlier frozen source remains unchanged.

[TailFiveCarryCoupling](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/TailFiveCarryCoupling.lean) strengthens the existing suffix interface to `r = 2*c + d`, where `c` is the actual exit of `norm(10::U,1)` and `d ≤ 1` is a later actual normalization exit. Its normalization proof is reused with attribution; that arithmetic is not counted as a separate new derivation.

When the actual prefix exit is0, `r ≤ 1`. The exact later words then have a phase13 source with head5–8 and tail3–6. [PhaseThirteenSmallCaps](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/PhaseThirteenSmallCaps.lean) proves original phase13 acceptance for bounded middle coefficients and endpoints at most8: both actual exits are0, and the full window retains discarded4. [PhaseThirteenTailShapes](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/PhaseThirteenTailShapes.lean) and [TailFivePhaseThirteen](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/TailFivePhaseThirteen.lean) preserve the shared words when extending the chain through phase13.

## The fixed `[3,9]` suffix reaches phase14

For `U = B ++ [3,9]`, the required prefix exit0 follows from the fixed suffix for every boundedB. The phase7 source becomes

```lean
[8,16] ++ ((10 :: B) ++ [3,9,10,4]) ++ [5]
```

[TailFiveNineSuffix](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/TailFiveNineSuffix.lean) and [TailFiveNinePropagation](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/TailFiveNinePropagation.lean) retain this exact suffix progression. Every unspecified prefix is bounded and built from the actual normalization digits.

| Complete source word | Retained suffix |
|---|---|
| Phase10 | `[0,1,1,4]` |
| Phase11 | `[1,2,5]` |
| Phase12 | `[z,4,10]`, with `2 ≤ z ≤ 3` |
| Phase13 | `[z+4,5]` |
| Phase14 | `[10]` |

[PhaseFourteenTailTen](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/PhaseFourteenTailTen.lean) proves original phase14 acceptance for every bounded `A ++ [10]`. The actual low exit is1. Both possible actual high exits are checked, and the complete window is `fourteenTailTenOut A ++ [5]`.

For precise attribution, the related original frame data are:

| Phase | Low inlet | High inlet | High-left coefficients for exits0/1 | Discarded right coefficient |
|---|---|---|---|---|
| 8 | 1 | 0 | 7 / 8 | 5 |
| 12 | 0 | 1 | 2 / 3 | 2 |
| 14 | 0 | 0 | 7 / 8 | 5 |

Thus phase14 shares the high inlet, left coefficients, and discarded5 with phase8; its low inlet differs. Relative to phase12, the high inlet, left coefficients, and discarded coefficient differ. This clarifies the comparison in the preserved source comment; the source proof itself uses the exact phase14 frame throughout.

[TailFivePhaseFourteen](../../../../lean/P196/SeamPeriod76/TerminalFiveTenEdgeChain/TailFivePhaseFourteen.lean) assembles eight original edges7–14. TenEdges then substitutes the attained equality `highEntryWord V = B ++ [3,9]` into this same chain. No existentially unrelated intermediate word enters the composition. Original accepted-width preservation yields all eleven widths18.

## Verification, attribution, and publication boundary

| Component | New modules | Audited endpoints |
|---|---|---|
| Alternate high entry | 4 | 8 |
| Terminal5 forward repair | 3 | 6 |
| Actual-prefix phase13 extension | 4 | 9 |
| Fixed-suffix phase14 extension | 4 | 9 |
| Indexed ten-edge composition | 1 | 2 |
| Total | 16 | 34 |

All32 final private checks passed:16 source-matched Lean4.19.0 compilations and 16 official lean4checker replays. Their total wall time is52.067265s, CPU time37.988077s, and peak memory478316KiB under oneCPU/8GiB/1200s per-check limits. Eleven endpoints use standard `Classical.choice` alongside `propext` and `Quot.sound`; the other twenty-three use only the latter two.

Three failed preliminary builds remain retained: the terminal5 suffix arithmetic mismatch, the phase13 shape rewrite, and the phase14 zero-port elaboration. A successful superseded phase13 shape build is also retained separately; it is not counted among the final32 checks. No failures are hidden or treated as successful evidence.

Existing original frame certificates, normalization bounds, append laws, deterministic-successor uniqueness, accepted-width transport, phase7/8/9/10 acceptance, and same-frame phase11 transport are credited. The shared phase12 theorem is imported from `P196.SeamPeriod76.ResetEntryLimits.PhaseTwelveTailTen`; it is not copied. The other external imports are `P196.SeamPeriod76.TerminalFiveEntry.TerminalFivePorts` and `P196.SeamPeriod76.SevenEdgeLimit.PhaseNineEleven`.

The single registry root `P196.SeamPeriod76.TerminalFiveTenEdgeChain.TenEdges` covers exactly these sixteen modules. Only eighteen import lines are relocated; all proof bodies, namespaces, and existing source comments are preserved. The public gate requires the external ResetEntryLimits parent to be available first.

This package supplies no numerical query, phase4 predecessor, phase15 acceptance, closed seam, N228 cycle, all-time decimal witness, ordinary196 entry, or proof/disproof of the196 conjecture. Those obligations remain separate from the finite chain proved here.

Current next-edge status: [N76TenEdgeLimit](terminal-five-phase-fifteen-limit.md) proves `tail5nine_no_phase15` for this exact leading10 forward family, including the attained instances supplied here. Its actual phase15 source head lies in8..10, while the original moving-cut theorem requires11. Thus the next edge is excluded for this family; it is not an outstanding extension. Other leading blocks and a compatible full return remain separate.

## Original repository gate

`python3 tools/verify.py --changed 1f70a8899886da85de48d9ed8b9158d221bd04bd` passed: 16 builds/16 fresh official kernel replays/34 audits;133.094068seconds wall,84.990196seconds CPU,489696KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.

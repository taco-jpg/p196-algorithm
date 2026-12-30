# A terminal5 construction through four original edges

**LEAN-VERIFIED:** 3 new modules /10 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

Every bounded finite middleM gives four consecutive original physical edges at phases6,7,8,9. WhenM has length14, all five seam words have width18. The [PhaseSixTail](../../../../lean/P196/SeamPeriod76/TerminalFiveFourEdgeChain/PhaseSixTail.lean) composition supplies the same complete intermediate words throughout.

The construction changes one coefficient in the earlier phase6 source. It starts at

```lean
repairedSource M = word 7 1 8 1 4 M
                 = [7,18] ++ (M ++ [1,4])
```

The [N76FlexibleCapChain](flexible-cap-three-edge-chain.md) source used `[0,4]` on the right. The present inner reset coefficient1 produces a retained terminal5 in the first successor. That change supplies the endpoint conditions needed at the later phase9 edge.

## The complete phase6 successor

`phase6_tail1_bridge` constructs a specificK from the actual low and reversed high normalizations ofM. It proves `K.length = M.length + 1`, bounds every coefficient ofK by18, and proves the original phase6 edge to

```lean
incomingTail 16 5 K = [8,16] ++ (K ++ [5])
```

The complete physical window is `[8,16] ++ (K ++ [5,5])`. The final5 is the discarded right border; the preceding5 remains in the actual successor. Both original ports are proved from the actual normalization traces.

## An adjustable phase7 terminal

[PhaseSevenTail](../../../../lean/P196/SeamPeriod76/TerminalFiveFourEdgeChain/PhaseSevenTail.lean) extends the earlier terminal4 interface to

```lean
incomingTail u z K = [8,u] ++ (K ++ [z])
```

for `10 ≤ u ≤ 18`, `z ≤ 8`, and boundedK. It proves the actual phase7 window is `17 :: tailOut u z K`, with

```lean
tailOut u z K = tailOutCore u z K ++ [10]
```

The moving cut removes exactly17, while10 is retained at the end of the successor. The original phase7 checker accepts that complete output. `tailOutCore_bounded` proves its core coefficients are at most18 from the original normalization digit bounds.

The already-published phase8 theorem for bounded `A ++ [10]` is then applied directly. `phase8_after_tail` proves the next original edge to `tailTenOut (tailOutCore u z K)`. The old phase8 computation is imported, not reimplemented.

## Terminal5 supplies the phase9 endpoints

[PhaseNine](../../../../lean/P196/SeamPeriod76/TerminalFiveFourEdgeChain/PhaseNine.lean) proves a sufficient original phase9 source shape

```lean
h :: (D ++ [z])
```

where `10 ≤ h ≤ 18`, `z ≤ 8`, and every coefficient ofD is at most18. The large first coefficient forces the actual high exit1; the small last coefficient forces the actual low exit0. The complete window is `oddNineOut Q ++ [10]`, which supplies the required right border.

For the selected incoming terminal5, let the actual middle carries be

```lean
c = (norm 10 K 1).2
e = (norm 10 K.reverse 0).2
```

`tail5_phase9_shape` proves that the actual phase8 successor has the complete form

```lean
(11 + e) :: (D ++ [2 + c])
```

with `D.length = K.length + 1` and boundedD. The existing carry bound gives binaryc,e, so the first coefficient is11 or12 and the final coefficient is2 or3. `phase9_after_tail5` applies the proved phase9 sufficiency theorem to this very word. No endpoint carry is independently chosen.

## Four connected original checks

`four_original_edges` composes these exact interfaces:

| Phase | Source | Target |
|---|---|---|
| 6 | `repairedSource M` | `incomingTail 16 5 K` |
| 7 | `incomingTail 16 5 K` | `tailOut 16 5 K` |
| 8 | `tailOut 16 5 K` | `tailTenOut (tailOutCore 16 5 K)` |
| 9 | `tailTenOut (tailOutCore 16 5 K)` | `oddNineOut (tailTenOut (tailOutCore 16 5 K))` |

The theorem contains all four original `mwedgeOK 10 (localEdge ...) = true` statements. `four_edges_width18` adds width18 for every one of the five seam words whenever `M.length = 14`. The final width uses the established actual-edge width equality.

This supplies a finite connected physical chain. It does not assert phase10 acceptance, a return to the initial word, an unbounded chain, or entry from the ordinary orbit of196.

## Verification and dependency scope

The new modules are `PhaseSevenTail` with four audited endpoints, `PhaseNine` with three, and `PhaseSixTail` with three. Their source bodies and `N76FlexibleCaps` namespace remain unchanged during public packaging. The registry root `P196.SeamPeriod76.TerminalFiveFourEdgeChain.PhaseSixTail` has exactly those three new modules in its closure.

The prior flexible normalization and phase8 acceptance interfaces are public dependencies from `N76FlexibleCapChain`. No older source file is copied into this result. The phase10 and five-edge work is a separate package.

All three new sources passed Lean4.19.0 compilation and official `lean4checker` replay. The successful checks used7.190022 seconds wall and 7.082475 seconds CPU in aggregate, with peak RSS463220KiB, under the established one-CPU/8GiB/1200-second limits. The10 endpoint audits use only standard `propext` and `Quot.sound` where needed. Two failed PhaseNine elaborations remain as private provenance; the final frozen source is the one packaged.

No numerical solver, model mutation, or frozen-input change was used for this publication. No accepted cycle, decimal Lychrel witness,196 membership, or decision of the196 conjecture is claimed.

## Original repository gate

`python3 tools/verify.py --changed 1298f3a3de318e2f91811597691388b688f2dbd0` passed: 3 builds/3 fresh official kernel replays/10 audits;51.957860seconds wall,50.894258seconds CPU,482220KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.

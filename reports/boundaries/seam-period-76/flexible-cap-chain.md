# Three consecutive physical edges with flexible caps

**LEAN-VERIFIED:** five modules /16 audited endpoints. Private compilation, official kernel replay, independent semantic review, and the unchanged public repository gate passed.

Every bounded finite middle wordM supplies three consecutive original physical edges at phases6,7,8. IfM has length14, all four seam words have width18. The [ThreeEdges](../../../lean/P196/Boundaries/Seam76/FlexibleCapChain/ThreeEdges.lean) theorem connects the complete computed words at each stage; it does not select unrelated successors with compatible endpoint data.

## A different phase6 source opens the connection

The earlier [N76ResetCaps](reset-caps.md) package proves that its literal source `cappedWord 0 0 4 M` cannot feed the literal next cap `cappedWord 8 1 0 N`. That scoped obstruction remains unchanged.

The present [PhaseSixFlexible](../../../lean/P196/Boundaries/Seam76/FlexibleCapChain/PhaseSixFlexible.lean) source uses

```lean
cappedWord 7 1 4 M = [7,18] ++ (M ++ [0,4])
```

for any finiteM whose coefficients are at most18. An exact kernel certificate checks the alternative cap parameters against the existing actual phase6 frame. The prior `capped_original_accepted` theorem then gives acceptance by the unchanged original checker.

The complete window is

```lean
[8,16] ++ (K ++ [4,5])
```

for a specificK built from the actual low and reversed high normalizations ofM. Lean proves `K.length = M.length + 1` and bounds every coefficient ofK by18. The phase6 cut discards the final5, giving the complete deterministic successor

```lean
[8,16] ++ (K ++ [4])
```

The final4 remains in the successor. It is part of the next source, not a border discarded by the first edge.

## Phase7 accepts the complete incoming word

[PhaseSeven](../../../lean/P196/Boundaries/Seam76/FlexibleCapChain/PhaseSeven.lean) treats the wider family

```lean
incoming u K = [8,u] ++ (K ++ [4])
```

under `10 ≤ u`, `u ≤ 18`, and boundedK. Both actual whole-source normalization exits are0. The proof computes the complete original window as `17 :: outgoing u K`; the moving cut removes exactly the required17.

`phase7_accepted` proves the original checker accepts that entire output. `phase7_next_formula` identifies it with the deterministic successor. The phase6 construction selects `u = 16`, which satisfies the stated interval without any additional condition onM.

The output is an explicit `zipWith` of the two actual normalization digit lists, including their actual carries. No free numerical carry valuation is substituted for either trace.

## The retained10 supplies the next physical edge

[PhaseEight](../../../lean/P196/Boundaries/Seam76/FlexibleCapChain/PhaseEight.lean) proves the full phase7 output identity

```lean
outgoing u K = outgoingCore u K ++ [10]
```

The retained last coefficient is10. The actual phase8 theorem accepts every source `A ++ [10]` with boundedA. Its low exit is1; both possible actual high exits satisfy the physical prefix condition. The complete phase8 window is `tailTenOut A ++ [5]`, so the required right border is exactly5.

The bound on `outgoingCore u K` follows from the original normalization digit bounds. Consequently `phase8_after_phase7` applies to the actual complete phase7 output. It neither removes the retained10 from the source nor assumes acceptance of the next edge.

## The composed three-edge theorem

For every boundedM, `three_original_edges` supplies the same boundedK and the following three original acceptances:

| Original phase | Source | Target |
|---|---|---|
| 6 | `cappedWord 7 1 4 M` | `incoming 16 K` |
| 7 | `incoming 16 K` | `outgoing 16 K` |
| 8 | `outgoing 16 K` | `tailTenOut (outgoingCore 16 K)` |

When `M.length = 14`, `three_original_edges_width18` also proves `K.length = 15` and length18 for all four seam words. The theorem contains all three `mwedgeOK 10 (localEdge ...) = true` statements. Its only source conditions are the bound and specified middle length.

These are consecutive physical edges. This result does not assert that the final seam passes phase9, closes a longer cycle, or belongs to an ordinary orbit starting from196.

## Flexible reset formulas, attribution, and verification

The [FlexibleNorm](../../../lean/P196/Boundaries/Seam76/FlexibleCapChain/FlexibleNorm.lean) module separately records the adjustable reset word

```lean
word h b e v z M = [h,10*b+e] ++ (M ++ [v,z])
```

with binaryb and `e,v ≤ 8`. Under its stated bounds, the actual carry enteringM isb, the whole low exit is0, and the reversed normalization enters the middle with0 when `z+r < 10`. These formulas retain the middle's actual normalization carries. The fixed reset-cap source, original frame table, carry bounds, complete-window equivalence, and deterministic-successor theorem are all reused from the published interfaces.

| New module | Audited endpoints |
|---|---:|
| `FlexibleNorm` | 4 |
| `PhaseSeven` | 4 |
| `PhaseEight` | 4 |
| `PhaseSixFlexible` | 2 |
| `ThreeEdges` | 2 |

All five source files passed compilation and official `lean4checker` replay under Lean4.19.0. The successful checks used8.606249 seconds wall and 8.490257 seconds CPU in aggregate, with peak RSS455356KiB, under the established one-CPU/8GiB/1200-second limits. The16 endpoint audits use only standard `propext` and `Quot.sound` where needed. The first failed PhaseSixFlexible elaboration remains as private provenance; the successful second source is the one packaged.

The public candidate preserves every source body and namespace. Only imports are relocated. The single registry root is `P196.Boundaries.Seam76.FlexibleCapChain.ThreeEdges`, with exactly five new modules in its closure. Already-published reset-cap sources are dependencies, not duplicate public files.

The later PhaseSevenTail, PhaseNine, and PhaseSixTail extension is a separate result and is not included here. This package makes no numerical query or frozen-input change. No accepted cycle, unbounded compatible chain, decimal Lychrel witness,196 entry, or conjecture decision is claimed.

## Original repository gate

`python3 tools/verify.py --changed cd8148672b05e1cdd8385101d5b805030d59d9e3` passed: five builds, five fresh official kernel replays, and 16 endpoint audits;54.667196seconds wall,54.118827seconds CPU,471984KiB peak RSS, one CPU/8GiB. Source and registry hashes match the frozen reviewed candidate.

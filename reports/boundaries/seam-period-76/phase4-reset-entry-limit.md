# A phase4 bound for the reset-entry suffix

**LEAN-VERIFIED:** 2 new modules /5 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

## Result

For arbitrary complete words `Q` and `A` and every natural coefficient `s`, original phase4 acceptance

```lean
mwedgeOK 10 (localEdge 4 Q (A ++ [s,11,0,2])) = true
```

implies `s≤11`. Consequently every target ending `[s,11,0,2]` with `s≥12` has no original phase4 predecessor. The theorem has no separate width, source-bound, or carry premise; original acceptance supplies the required facts.

The exact proposed phase5 source

```lean
[3,4,11,9,3,10] ++ (W ++ [10,10,0,13,11,0,2])
```

ends `[13,11,0,2]`, so it has no original phase4 predecessor for any `W` or source `Q`. This includes its width18 specialization at `W.length=5`. The result concerns that precise proposed entry, not the validity of separately proved phase5/6 edges.

## Physical projection

The two new modules reuse `PhaseFourAncestry.phase4_actual_window` unchanged through the canonical `P196.Boundaries.Seam76.EarlyAncestry.OriginalPhaseFive` dependency. The original frame has low inlet0, high inlet0, low border `4+lo`, high-left border `1+hi`, and discarded right coefficient5.

Original accepted-width equality first permits the exact source decomposition `Q=P++[a,b,c,d]`, with `A.length=P.length`. The actual normalization streams split into a prefix window equal to `A++[s]` and the four exact rows `[11,0,2,5]`. The final5 is the physical discarded border; it remains in the equations used by the proof.

The scalar endpoint applies only to those explicit equations and bounded coefficients. Their zero row and adjacent rows force `a=1`, `b=9`, `c=10`, and `d=1` or `d=10`. The source's reverse carry into `P` is then exactly0. At the last retained prefix coordinate,

```lean
s = (1 + (norm 10 P 0).2) % 10 + y
```

where `y` is the actual corresponding high digit or high-left boundary coefficient. The bounded source gives `(norm 10 P 0).2≤1`, so the low contribution is at most2. The high contribution is at most9; its possible boundary value is also covered. Thus `s≤11`, including the case `P=[]`. No independent carry bit or hidden positive-prefix assumption is introduced.

## Registered Lean endpoints

| Module | Endpoint | Certified statement |
|---|---|---|
|`PhaseFourResetScalar`|`phase4_reset_tail_scalar`|The four explicit rows force source tail `[1,9,10,1]` or `[1,9,10,10]`.|
|`PhaseFourResetInverse`|`phase4_reset_projection`|Original acceptance yields the full normalized prefix equality and four tail rows.|
|`PhaseFourResetInverse`|`phase4_target_s1102_le_eleven`|Any original accepted target `A++[s,11,0,2]` satisfies `s≤11`.|
|`PhaseFourResetInverse`|`phase4_large_s1102_impossible`|Every target with that suffix and `s≥12` is rejected at original phase4.|
|`PhaseFourResetInverse`|`planned_phase5_source_no_original4`|The exact proposed phase5 entry ending `[13,11,0,2]` has no phase4 predecessor.|

Every endpoint remains in namespace `N76FlexibleCaps.EarlyRepairLimits`. The new substance is the four-tail constraint, its actual original-window projection, and the resulting upper bound. Source-tail decomposition, equal-length zip splitting, digit/carry bounds, and coordinate extraction reuse established methods. No old ancestry module is copied into this result.

The statement is necessary only; neither sharpness nor a converse is proved. It does not exclude every reset family or every phase5/6 construction, and it asserts no closed seam, ordinary196 membership or exclusion, or decision of P196.

## Verification and packaging

The two final sources have four successful source-matched checks: one Lean build and one official kernel replay per module, all on the first attempt. There are no failed attempts for these two modules. All five endpoint axiom lists are exactly `propext` and `Quot.sound`. Existing checks used one CPU, an8GiB address-space limit, and1200s CPU/wall limits. Combined successful wall time was31.297445734s, combined CPU time22.624078s, and maximum peak RSS699256KiB.

The independent semantic review is `reset_entry_limit_semantic_review.json`, SHA256 `d3c9f7c6e31b89ba07089132257c1189489ff86fd2eead6cc36969b506a9e372`, with151 enumerated pins. The source freeze is SHA256 `5ecac55cb7edb7a6b6fea26821d77216b566895f56187b44a8361079c167d044`. The new bundle retains these records, exact sources, all four successful receipts/logs/snapshots, and the existing parent evidence.

The publication candidate contains exactly [PhaseFourResetScalar.lean](../../../lean/P196/Boundaries/Seam76/EarlyResetEntryLimit/PhaseFourResetScalar.lean) and [PhaseFourResetInverse.lean](../../../lean/P196/Boundaries/Seam76/EarlyResetEntryLimit/PhaseFourResetInverse.lean), five endpoints, and one registry root. Only two imports are relocated; all other source bytes and namespaces remain unchanged. The canonical `N76EarlyAncestry` parent was published unchanged at `5bdc98627ad2b073165ffe9d3736b9ac7bb223f0` before this gate. Independent candidate review and the unchanged gate have now passed; their receipt is recorded below. Packaging performs no new proof checks, numerical query, or public repository mutation.

## Original repository gate

`python3 tools/verify.py --changed c98b7936c3377303f37827f58b85f36139ead427` passed: 2 builds/2 fresh official kernel replays/5 audits;62.210447seconds wall,61.543714seconds CPU,715060KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.

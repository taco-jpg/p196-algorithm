# Leading12 obstruction for six original checker edges

**LEAN-VERIFIED:** 4 new modules /8 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

## Exact statement

For every finite coefficient word `Z` bounded by18, define the complete words

```lean
Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (12 :: Z)))
Q11 := nextSeam 10 Q10
Q12 := oddNineOut Q11
Q13 := nextSeam 12 Q12
Q14 := oddThirteenOut Q13
Q15 := nextSeam 14 Q14
```

For every target word `Y`, `leading12_no_six_original_edges` proves

```lean
¬ (mwedgeOK 10 (localEdge 10 Q10 Q11) = true ∧
   mwedgeOK 10 (localEdge 11 Q11 Q12) = true ∧
   mwedgeOK 10 (localEdge 12 Q12 Q13) = true ∧
   mwedgeOK 10 (localEdge 13 Q13 Q14) = true ∧
   mwedgeOK 10 (localEdge 14 Q14 Q15) = true ∧
   mwedgeOK 10 (localEdge 15 Q15 Y) = true)
```

The theorem has no width premise or right-tail restriction on `Z`. It excludes this conjunction on the displayed shared words. It does not assert that a particular earlier edge always fails, or that the first five edges are accepted. Those five original checker premises are introduced inside the contradiction proof and supply the bounds on `Q10` through `Q14`.

## Actual prefix coupling

Every carry below is an exit of an actual normalization of the same displayed word or its complete reversed remainder. The new proof retains the dependence between neighboring coefficients.

| Word | Proved prefix possibilities | Source of the restriction |
| --- | --- | --- |
| `tailOutCore 16 5 (12 :: Z)` | `[13,x]`, `5 ≤ x ≤ 6` | Actual low normalization from1 and reverse normalization from0 |
| `tailTenOut (tailOutCore 16 5 (12 :: Z))` | `[12,v]`, `9 ≤ v ≤ 10` | Actual phase8 normalization; its remaining word has length `Z.length+2` |
| `Q10` | `[6,r]`, `r ≤ 2`, or `[5,9,q]`, `1 ≤ q` | One shared reverse carry determines both branches |
| `Q11` | `[12,s]`, `6 ≤ s ≤ 8`; `[11,15]`; or `[11,14,m]`, `10 ≤ m ≤ 18` | Original phase10 frame with inlets0/1 |
| `Q12` | `[5,n]`, `13 ≤ n ≤ 18`, or `[4,m]`, `10 ≤ m ≤ 12` | Exact odd normalization of the preceding alternatives |
| `Q13` | `[7,s]`, `9 ≤ s ≤ 14`, or `[6,m]`, `5 ≤ m ≤ 7` | Original phase12 frame with inlets0/1 |
| `Q14` | First coefficient in `{12,14,15}` | Actual phase13 normalization; the second branch clears the reverse carry |
| `Q15` | First coefficient in `{10,12,13}` | Original phase14 frame with inlets0/0 and actual high exit1 |

The strict condition `1 ≤ q` is essential. In the `[5,9,q]` branch, the preceding actual reverse exit is0. The normalized remainder is nonempty because its length is `Z.length+2`. Its first paired coefficient is therefore positive. A zero at that coordinate cannot be selected independently of the normalizations.

The next phase10 split also retains the actual reverse exit of `q :: F`. Exit1 gives `[11,15]`; exit0 gives `[11,14,q+9]`, with `10 ≤ q+9 ≤ 18`. At phase12, the second coefficient then forces a precise carry into the first. These coupled restrictions eliminate the head11 possibility that a looser independent-coefficient estimate would retain.

The `nextSeam` projections use the original `middleWindow`, its actual phase frame, and the prescribed take/drop lengths. Cropping a computed window does not establish acceptance. The final theorem explicitly assumes all six original checker propositions only within the contradiction proof.

The existing `N76MovingCutPhysical.accepted_left_cut` theorem at table index1 applies to original phase15. Its singleton allowed triple is `(11,1,1)`, so every accepted nonempty phase15 source must begin with11. Applying that existing theorem to `Q15` contradicts the newly derived set `{10,12,13}`, for every target `Y`.

## Modules and endpoints

All theorem namespaces remain `N76FlexibleCaps`.

| Module | Registered endpoints |
| --- | --- |
| [LeadingTwelvePrefix.lean](../../../lean/P196/Boundaries/Seam76/Leading12Limit/LeadingTwelvePrefix.lean) | `odd12_nine_ten_prefix`, `leading12_phase10_prefix` |
| [LeadingTwelveMiddle.lean](../../../lean/P196/Boundaries/Seam76/Leading12Limit/LeadingTwelveMiddle.lean) | `leading12_phase11_prefix`, `leading12_phase12_prefix` |
| [LeadingTwelveLate.lean](../../../lean/P196/Boundaries/Seam76/Leading12Limit/LeadingTwelveLate.lean) | `leading12_phase13_prefix`, `leading12_phase14_prefix`, `leading12_phase15_prefix` |
| [LeadingTwelveBarrier.lean](../../../lean/P196/Boundaries/Seam76/Leading12Limit/LeadingTwelveBarrier.lean) | `leading12_no_six_original_edges` |

The single registry root is `P196.Boundaries.Seam76.Leading12Limit.LeadingTwelveBarrier`. Its exact local closure contains these four modules. The canonical external import is `P196.Boundaries.Seam76.TenEdgeLimit.LeadingTenBarrier`; that parent must be available before the public gate. Its source is bound to the frozen parent candidate. No parent source is duplicated in this package.

## Verification and retained attempts

The eight final checks comprise one successful Lean4.19.0 build and one official `lean4checker` replay per module. Each final source matches both retained check snapshots. All eight endpoints use only `propext` and `Quot.sound`. The checks used one CPU, an8GiB memory limit, and 1200-second CPU/wall limits. Total successful wall time was17.154210s, CPU time12.731441s, and peak memory479828KiB.

Three earlier failed builds remain pinned with their source snapshots, logs, and receipts. They left unresolved an associative arithmetic identity, a local carry-definition unfolding, and the introduction of checker premises before extracting bounds. Their failure logs are retained separately from the eight successful checks; they are not accepted proof evidence. The final sources have no `sorry`, `admit`, `native_decide`, or added axiom. One final build emits only an unnecessary-`simpa` style warning.

The independent source review rechecked323 pinned artifacts, including all283 unchanged parent pins. Packaging performs no new proof build, kernel replay, numerical query, or public repository edit. The manifest records every import substitution, source/body hash, endpoint, retained failure, and publication dependency.

## Attribution and limits

The new result is the actual coupled leading12 prefix analysis and its six-checker obstruction. The actual decimal normalizer, existing phase9 acceptance, original frames, `nextSeam`, prior list/window plumbing, and phase15 moving-cut classification are reused. The scalar table is not re-enumerated. The separate leading10 obstruction in `N76TenEdgeLimit` remains unchanged.

This package proves no phase6 predecessor, acceptance of the first five continuation edges, fixed earlier point of failure, closed seam, all-time decimal witness, ordinary196 orbit entry, or decision of P196. Other leading coefficients and other complete-word continuations remain outside this theorem.

## Original repository gate

`python3 tools/verify.py --changed 1b16f884a34118d5e176b925043e9c4f038e052e` passed: 4 builds/4 fresh official kernel replays/8 audits;54.822034seconds wall,53.416504seconds CPU,491608KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.

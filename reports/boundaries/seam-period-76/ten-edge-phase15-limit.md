# An exact phase15 limit of the attained terminal5 chain

**LEAN-VERIFIED:** 4 new modules /9 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

The positive forward family used by N76TenEdgeChain begins

```lean
[8,16] ++ ((10 :: B) ++ [3,9,10,4]) ++ [5]
```

for any bounded finite coefficient wordB. Its original phases7–14 remain accepted, as proved in the external positive package. This result proves that its exact next source cannot accept an original phase15 edge to any target. The obstruction holds without a width premise.

The actual phase15 source begins with a coefficient between8 and 10. The existing original-checker moving-cut theorem requires11. New content is the coupled prefix propagation establishing that bound; the phase15 scalar table is reused unchanged.

## Exact endpoint and shared words

[LeadingTenBarrier](../../../lean/P196/Boundaries/Seam76/TenEdgeLimit/LeadingTenBarrier.lean) uses the same complete words as the positive construction:

```lean
K   := tail5RepairMiddle (B ++ [3,9])
Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 K))
Q11 := nextSeam 10 Q10
Q12 := oddNineOut Q11
Q13 := nextSeam 12 Q12
Q14 := oddThirteenOut Q13
Q15 := nextSeam 14 Q14
```

`tail5nine_phase15_prefix` proves `∃ A a, 8 ≤ a ∧ a ≤ 10 ∧ Q15 = a :: A`. For arbitrary targetZ, `tail5nine_no_phase15` proves

```lean
mwedgeOK 10 (localEdge 15 Q15 Z) ≠ true
```

Both statements assume only that each coefficient ofB is at most18. The source is proved nonempty by its explicit prefix. There is no independently chosen carry, minimum width, or assumed phase15 acceptance in the prefix calculation.

The result is stated on the forwardB family. N76TenEdgeChain supplies attained instances through its exact highEntryWord decomposition; this package keeps that positive construction external and does not duplicate its entry or forward proofs.

## Coupled prefix propagation

[LeadingTenPrefix](../../../lean/P196/Boundaries/Seam76/TenEdgeLimit/LeadingTenPrefix.lean) begins with the fixed leading coefficient10. Actual normalization first gives core prefix `[13,x]` with `1 ≤ x ≤ 2`, then prefix `[12,x+4]`, and finally the phase10 prefix `[5,q]` with `11 ≤ q ≤ 14`. Each coefficient uses the actual reversed normalization of the same remainder.

[LeadingTenTransport](../../../lean/P196/Boundaries/Seam76/TenEdgeLimit/LeadingTenTransport.lean) projects the original `nextSeam` definition at the relevant zero-move frames. Its private one- and two-coefficient helpers preserve the complete source's take length; they assert prefix identities, not acceptance. The already proved positive edges provide acceptance and all required source bounds.

| Word | Proved prefix information |
|---|---|
| Q10 | `[5,q]`, with `11 ≤ q ≤ 14` |
| Q11 | `[11,q-4]`, with `7 ≤ q-4 ≤ 10` |
| Q12 | Head3, or prefix `[4,m]` with `m ≤ 2` |
| Q13 | Head5, or prefix `[6,m+4]` with `m+4 ≤ 6` |
| Q14 | Head between10 and 12 |
| Q15 | Head between8 and 10 |

The crucial restriction appears in [LeadingTenCoupling](../../../lean/P196/Boundaries/Seam76/TenEdgeLimit/LeadingTenCoupling.lean). For a phase11 source `11 :: s :: A`, let `e` be the actual exit of `norm(A.reverse,0)` and let `d=(s+e)/10`. Its complete odd successor begins

```lean
(3+d) :: ((s+1)%10 + (s+e)%10) :: F
```

When `d=1` gives the larger head4, the same values ofs and e force the neighboring coefficient to be at most2. That adjacent constraint survives the actual phase12 frame: head4 becomes prefix `[6,m+4]`, with its second coefficient at most6. This clears the inward high carry before the6 during phase13 normalization, giving head12 exactly. The head3 branch instead gives head5 at Q13 and head10 or11 at Q14.

Both phase12 transport lemmas use the certified high inlet1. At phase14, low inlet0 and high inlet0 turn a source head `h ∈ [10,12]` into `h-2`, yielding the final interval8–10. The proof never combines independent extremal carries from incompatible prefix cases.

## Reusing the physical phase15 table

The imported `N76MovingCutPhysical.accepted_left_cut` applies to every actual nonempty source accepted by the original checker. At its index1, the phase is15 and the allowed triple is the singleton `(11,1,1)`: source head11, actual inward high carry1, and actual high exit1.

Assuming an accepted phase15 edge from `a :: A` therefore forces `a=11`, contradicting the derived bound `a≤10`. The source-bound and actual-port integration belongs to the existing public PhysicalLeft theorem; this package does not rederive that classification.

## Verification and publication scope

The endpoint counts are LeadingTenPrefix1, LeadingTenTransport4, LeadingTenCoupling2, and LeadingTenBarrier2. All four final modules compiled and passed official lean4checker replay under Lean4.19.0. The eight successful checks total13.955360s wall and 10.313325s CPU, with peak472352KiB, under oneCPU/8GiB/1200s per-check limits. The two final assembly endpoints include standard `Classical.choice`; the other seven use only `propext` and `Quot.sound`.

One failed LeadingTenTransport build remains retained with its exact source, receipt, and log. That draft incorrectly asserted phase12 high inlet0 and also left two simplifications unresolved. The actual frame certificate rejected the incorrect inlet. The final source consistently uses high inlet1 and source-matched reverse normalizations in both phase12 lemmas.

The existing positive eight-edge family, actual normalizer, original frame certificates, accepted coefficient bounds, and public moving-cut table are credited. The new proofs propagate this family's coupled head/neighbor information through the exact shared words. No numerical query or generic solving algorithm is added.

The single root `P196.Boundaries.Seam76.TenEdgeLimit.LeadingTenBarrier` covers exactly four new modules. Four import lines are relocated; the existing PhysicalLeft public import is unchanged. All proof bodies, namespaces, and comments are preserved. The external imports are `P196.Boundaries.Seam76.TenEdgeChain.TailFivePhaseFourteen` and `P196.Boundaries.Seam76.MovingCutPorts.PhysicalLeft`; the positive parent must be available before the public gate.

The rejection applies to this fixed leading10 source family. It excludes no other leading coefficient, reset construction, arbitrary N228 seam, or ordinary196 orbit state. It supplies no closed-cycle result, all-time decimal witness, or proof/disproof of the196 conjecture.

## Original repository gate

`python3 tools/verify.py --changed 7fe3c5dbf833f9018f0013d3ec7a0abe5d5f925a` passed: 4 builds/4 fresh official kernel replays/9 audits;52.063222seconds wall,51.661334seconds CPU,489328KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.

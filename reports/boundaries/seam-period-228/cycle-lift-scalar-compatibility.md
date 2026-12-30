# N228 original seam target with scalar compatibility

**LEAN-VERIFIED:** eight modules / 26 audited endpoints. Every source has passed Lean compilation and official kernel replay. The unchanged public repository gate passed all eight builds, eight fresh official kernel replays, and 26 endpoint axiom audits.

The result supplies an exact three-lap target for the existing 76-phase moving fixture. Original acceptance of its first 228 seam edges implies all 456 original checks, an ordinary 456-step seed return with counter gains `(3,18)`, and a positive ordinary Lychrel family. The statement remains conditional on actual accepted seams. The accompanying mass calculation permits root residue `2 mod 9`; it does not construct a seam or establish reachability from 196.

## Original physical target

`N228Construction.edge228 Q t` is exactly

```lean
N76CycleLift.localEdge t (Q (t % 228)) (Q ((t + 1) % 228))
```

`First228 Q` requires `MovingWall.mwedgeOK 10 (edge228 Q t) = true` for each `t < 228`. `Target Q` requires the same original checker for each `t < 456`. The absolute phase `t` still controls the original pieces, trims, frame, normalization, and guards. The displacement identity is `t * 30 / 228 = displacement t`.

The three seam laps are independently indexed. No equality between `Q 0`, `Q 76`, and `Q 152` is assumed. Pairwise inequality is also not required; this is not a minimal-period-228 theorem. The literal target identities retain these actual returns:

| Absolute phase | Target seam | Target physical pieces |
|---|---|---|
| 75 | `Q 76` | `pieces 76` |
| 151 | `Q 152` | `pieces 152` |
| 227 | `Q 0` | `pieces 228` |
| 455 | `Q 0` | `pieces 456` |

[`Target.lean`](../../../lean/P196/ThreeLapSeamCycles/CycleLift/Target.lean) proves `first228_seams_bounded` directly from accepted physical source junctions. [`PhaseReduction.lean`](../../../lean/P196/ThreeLapSeamCycles/CycleLift/PhaseReduction.lean) extends the existing `localEdge_shift76_variable` to `localEdge_mod76`, keeping the same arbitrary source and target seam words on both sides. Because 228 is divisible by 76, this shared equivalence transports each accepted phase `t % 228` to its actual absolute phase. `all456_from_first228` therefore proves the full original target without imposing a 76-periodic seam.

## Shared ordinary assembly

[`ClosedAssembly.lean`](../../../lean/P196/ThreeLapSeamCycles/CycleLift/ClosedAssembly.lean) exposes a shared interface for any seam stream `S` with `S 456 = S 0` and all 456 original edge checks. It imports the already proved `N152Audit.unrolled_ledger_eq`, `unrolled_end`, and `unrolled_checked`, plus the existing `N76CycleLift.cycle_ledger`. It does not duplicate their unrolled induction or recompute a ledger table.

[`Assembly.lean`](../../../lean/P196/ThreeLapSeamCycles/CycleLift/Assembly.lean) specializes this interface to `S t = Q (t % 228)`. Its three exported consequences are:

* `cycle228_checked`: the original closed MovingWall cycle check succeeds.
* `cycle228_ordinary_return`: for `a ≥ 2`, `k ≥ 2`, the ordinary decimal orbit returns after 456 steps to the same seed family with counters `a + 3`, `k + 18`.
* `lychrel_from_first228`: the same seed is positive and satisfies the ordinary `Lychrel 10` predicate.

These proofs reuse `MovingWall.mwchain_run`, `MovingWall.lychrel_of_mwcycle`, the established counter ledger, and the existing seed positivity proof. The physical closure is `Q (456 % 228) = Q 0`; neither earlier lap is silently closed.

## Scalar compatibility and actual necessary mass relations

The established mass recurrence from [`N152LapCharge`](../seam-period-152/mass-charge-from-edge-acceptance.md) has the 76-step map `s ↦ 7*s mod 9`. [`ScalarCompatibility.lean`](../../../lean/P196/ThreeLapSeamCycles/CycleLift/ScalarCompatibility.lean) reuses that formula with the periodic offset to prove

\[
\operatorname{advance}(228,s)=s\bmod 9.
\]

Every root residue therefore admits a scalar 228-step closed schedule. The concrete root class used by the extensions follows `2 → 5 → 8 → 2`. This scalar schedule is only a necessary compatibility calculation; it contains no physical normalization witness.

[`PhysicalMass.lean`](../../../lean/P196/ThreeLapSeamCycles/CycleLift/PhysicalMass.lean) obtains the recurrence from actual `First228 Q`, using the published `accepted_mass_step` with the actual same-word 76-phase transport. It then reuses `recurrence_follows` on the three indexed laps. Writing `M_t = (Q (t % 228)).sum`, the result is

\[
M_{76}\equiv 7M_0,\qquad M_{152}\equiv4M_0,\qquad M_0\equiv7M_{152}\pmod9.
\]

The last equality uses the accepted phase `227 → Q 0`. No N152 mass-zero theorem enters this argument. Under `M_0 % 9 = 2`, the actual root residues are `5` at phase 76 and `8` at phase 152.

## Separately verified seed and affine-row extensions

[`SeedCompatibility.lean`](../../../lean/P196/ThreeLapSeamCycles/CycleLift/SeedCompatibility.lean) reuses the separately published [`N152SeedReachability.SeedResidue`](../../../lean/P196/SeamPeriod152/SeedOrbitDisjointness/SeedResidue.lean) formula

\[
\operatorname{seed}(Q,a,k)\bmod9=(2\sum Q_0+3k)\bmod9.
\]

For root mass `2 mod 9` and `k = 4`, `mass2_seed_mod9` proves that the seed matches `196 % 9`. `mass2_ordinary_interface` combines this modular fact with the conditional positive Lychrel conclusion and the actual root residues. Matching modulo 9 is not a claim that 196 reaches this family. Root mass 2 is an explicitly selected compatible branch, not a universal consequence of `First228`.

[`PhaseRows.lean`](../../../lean/P196/ThreeLapSeamCycles/CycleLift/PhaseRows.lean) independently reuses the existing 76-step recurrence on each indexed lap to prove, for every `t < 228`,

\[
M_t\bmod9=\operatorname{advance}(t,2).
\]

With `Width18 Q`, accepted source coefficients lie in `[0,18]`, so `M_t ≤ 324`. `first228_width18_mass2_row` exports the exact necessary integer row

\[
M_t-9q_t=\operatorname{advance}(t,2),\qquad 0\le q_t\le36.
\]

The same theorem strengthens the upper bound to 35 when `advance t 2 ≠ 0`. It uses the existing `sum_bound` theorem. This package supplies a parametric Lean row theorem; it does not introduce a new literal 228-entry residue table or prepare a numerical input. A future accepted candidate would need its ordinary seed instantiated at the stated counters before applying the seed-residue conclusion.

## Attribution and bounded anti-duplication evidence

The general multi-lap idea, original MovingWall soundness, variable 76-phase transport, counter ledger, ordinary seed formula, and one-lap mass calculation are prior work. The new content is their original-checker N228 connection, shared arbitrary-stream closed assembly, three-lap compatibility, and the two explicit extensions above.

The prior private N152/D20 audit already searched exact N228/D30 and period-228 records; that search is credited rather than repeated as a new result. The additional scoped audit inspected current repository sources/reports/results and returned issue-476 claims, locating no matching named N228 target. This is evidence about the inspected records, not a proof of global novelty. Earlier period-three work in a different T12 fixture and the Agent101 24-phase exterior/72-step centre remain distinct existing work.

## Verification and limits

The six-module core has 22 endpoints; the two separately frozen extensions add four. Private source-matched compilation and official `lean4checker` replay passed for all eight modules under Lean 4.19.0, with the existing one-CPU, 8 GiB, 1200-second bounds. Successful checks used 12.467 CPU seconds in total, with maximum peak RSS 461036 KiB. The first PhaseRows build left a zero-block normalization goal; the existing `advance_mod` theorem resolved it, with the failed attempt retained. All six core modules remained byte-identical to their initial verified freeze.

The endpoint audit contains only the standard `propext`, `Classical.choice`, and `Quot.sound` axioms where needed; `three_lap_targets` is axiom-free. The registry records every printed endpoint. Public relocation changes import lines only; the unchanged repository gate against `9adbd777243a30490f357162a1c9c9b5cf5ee571` passed in69.116123 seconds wall time,68.479107 CPU seconds, with475824 KiB peak child memory.

No accepted N228 seam, numerical feasibility verdict, full width-18 exclusion, 196 reachability proof, or decision of the 196 conjecture is supplied. No frozen N152 input, previous solver run, or separately owned T72 investigation is changed by this proof package.

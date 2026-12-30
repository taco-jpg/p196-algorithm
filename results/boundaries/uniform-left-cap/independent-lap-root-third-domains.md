# Actual LEFT third coefficients at independent lap roots

## Actual rotation-one LEFT root third coefficient

Canonical module: [RotationOne.lean](../../../lean/P196/Boundaries/UniformCaps/UniformLeftRootThird/RotationOne.lean).
Canonical registry: [UniformLeftRootThird.json](../../../lean/registry.d/boundaries/uniform-caps/uniform-left-root-third/UniformLeftRootThird.json), with six public endpoints across two modules. The RotationOne subset below retains its original three.


Current scope map: the original RotationOne module and its three endpoints are covered by the [completed spatial-cap receipt](../../../reports/verification/integration/spatial-bulk-and-cap-gluing/verification.json). The later MiddleLap module is covered by its [separate completed canonical receipt](../../../reports/verification/integration/middle-lap-and-fifth-support/verification.json), with current source coverage in the [latest binding](../../../docs/audit/latest_intake_binding.json). That later gate checks six modules and eleven endpoints with six fresh replays, including the new Fifth support package. The standalone compilation and dependency-pin statements below preserve their original proof histories.

Original premise: `ReturningLeftCap 1 Q` with `3 ≤ (Q 0).length`.
Conclusion: `tail2 (Q 0) ≤ 5 ∨ (9 ≤ tail2 (Q 0) ∧ tail2 (Q 0) ≤ 14)`.
The canonical `leftRowsB 1 rows = true` checker has the same necessary consequence.
This excludes root values 6, 7, 8, 15, 16, 17, 18 from that actual coefficient.
The existing root-pair theorem retains true 227-to-0 closure; three actual opening edges are reused.
Actual inward prefix carries are retained; no chosen suffix or extra carry premise is added.
The generic three-edge arithmetic endpoint is also registered.
The original local Lean 4.19 compilation, official kernel replay and four declaration audits passed. Three RotationOne public endpoints are registered; the original four-audit receipt is not a claim of four registered endpoints. The separate MiddleLap extension below adds three more. [The intake checkpoint](../../../research/boundaries/periodic-caps/spatial-bulk-integration-20261224/README.md) preserves the source and receipt provenance. [Current exact-source coverage](../../../docs/VERIFICATION.md#current-active-verification) is recorded separately.
Only propext, Classical.choice, and Quot.sound occur; all 102 dependency source/object pins were reused unchanged.
The first failed omega automation attempt is retained; explicit quotient cases repair it.
This is a necessary constraint, with no cap witness, exhaustion claim, or P196 verdict.
No native constructor model or frontier was changed.


## Checked middle-lap third coefficient

Module: [MiddleLap.lean](../../../lean/P196/Boundaries/UniformCaps/UniformLeftRootThird/MiddleLap.lean).
For original `ReturningLeftCap 0 Q` with root width at least3,
`tail2 (Q 76)` belongs to `[4,9]` or `[13,18]`.
The proof uses the actual76-to77-to78-to79 edges and their actual prefix carries.
The lap-root pair theorem retains the complete original227-to0 closure.
No equality between the three independent lap-root rows is assumed.
The complete finite-row checker inherits the same consequence.
The same project adds `middle_third_of_opening_edges`, `returning_left_rotation_zero_middle_third` and `checked_left_rotation_zero_middle_third`, for six registered endpoints across two modules.
Standalone Lean4.19 compilation and official replay both passed.
The original four printed axiom lists include the private arithmetic lemma and use only propext, Classical.choice and Quot.sound; three additional public endpoints are registered.
All114 dependency source/object pairs were reused unchanged.
At the285-child boundary,65 READY rotation0 states still allowed2,3,12:195 excluded occurrences.
This was a read-only computational count on one frozen preparation boundary. No Lean program/frontier correspondence, model activation or search exhaustion is established by it.
[Full checked source and evidence](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8028077655).
[The middle-lap intake checkpoint](../../../research/boundaries/uniform-left228/middle-lap-20261224/README.md) preserves the original source/receipt pins and staging history; [current exact-source coverage](../../../docs/VERIFICATION.md#current-active-verification) determines the current union status.
P196 remains undecided; no accepted cap or decimal witness has been obtained.

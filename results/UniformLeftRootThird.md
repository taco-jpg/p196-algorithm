# Actual rotation-one LEFT root third coefficient

Current verification: this package and its three registered endpoints are included in the [completed canonical union report](../reports/research/F86SpatialBulk/verification.json), with exact source coverage recorded by the [current binding](../docs/audit/current_intake_binding.json). The standalone compilation and dependency-pin statements below are preserved as the original proof history.

Canonical module: `lean/P196/UniformLeftRootThird/RotationOne.lean`.
Canonical registry: `lean/registry.d/UniformLeftRootThird.json`.
Original premise: `ReturningLeftCap 1 Q` with `3 ≤ (Q 0).length`.
Conclusion: `tail2 (Q 0) ≤ 5 ∨ (9 ≤ tail2 (Q 0) ∧ tail2 (Q 0) ≤ 14)`.
The canonical `leftRowsB 1 rows = true` checker has the same necessary consequence.
This excludes root values 6, 7, 8, 15, 16, 17, 18 from that actual coefficient.
The existing root-pair theorem retains true 227-to-0 closure; three actual opening edges are reused.
Actual inward prefix carries are retained; no chosen suffix or extra carry premise is added.
The generic three-edge arithmetic endpoint is also registered.
Lean 4.19 compilation, official kernel replay, and all four axiom audits passed.
Only propext, Classical.choice, and Quot.sound occur; all 102 dependency source/object pins were reused unchanged.
The first failed omega automation attempt is retained; explicit quotient cases repair it.
This is a necessary constraint, with no cap witness, exhaustion claim, or P196 verdict.
No native constructor model or frontier was changed.

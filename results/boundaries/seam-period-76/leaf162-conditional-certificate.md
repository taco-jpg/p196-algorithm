# Checked conditional N76 Leaf162 certificate
Label: LEAN-VERIFIED.
Publishes an existing private certificate with all 13 original theorem signatures retained.
For `x : Nat → Int`, 79 listed finite-domain premises and 38 listed `Covered` rows are incompatible with
`x 503 = 5`, `x 4768 = 1`, and `x 4769 = 1`.
The wrapper closes its eight fixed subleaves by exhaustive case splits under those premises.
The sole proof repair replaces unavailable `by_contra` with `Classical.byContradiction` and `intro`.
Ten modules compiled and independently kernel-replayed with Lean 4.19.0; all 13 axiom audits passed.
Physical projection, a parent partition, and global N76 exclusion remain unproved by this package.
No accepted moving-wall cycle, decimal witness, all-time finding, or conjecture decision is supplied.
Lean: `lean/P196/Boundaries/Seam76/Leaf162Checked/`; registry: `lean/registry.d/boundaries/seam76/leaf162-checked/N76Leaf162Checked.json`.
Exact scope, source provenance, and verification: `reports/boundaries/seam-period-76/leaf162-conditional-certificate.md`.

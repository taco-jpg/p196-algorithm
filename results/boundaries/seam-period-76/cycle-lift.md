# N76CycleLift

**Label: LEAN-VERIFIED.**

For the original N76 assembly, acceptance of its first 76 edges implies acceptance of all 456 edges, with no seam-width premise.
The complete original cycle has gains `(3,18)` and minimum counters `(2,2)`.
For every `a,k >= 2`, its seed returns after 456 ordinary decimal steps with those gains and is positive and Lychrel for all time.
The proof supplies the missing raw-list phase/carry/trim lift from the first 76 original checker acceptances.
No accepted `Q` or concrete decimal Lychrel witness is constructed; N76 existence and the global decimal existence conjecture remain unresolved.

Lean: [`VariableLift.lean`](../../../lean/P196/Boundaries/Seam76/CycleLift/VariableLift.lean).
Registry: [`N76CycleLift.json`](../../../lean/registry.d/boundaries/seam76/cycle-lift/N76CycleLift.json).
Report: [`N76CycleLift.md`](../../../reports/boundaries/seam-period-76/cycle-lift.md).

# Exact W20/V3 junction boundary dynamics
Label: LEAN-VERIFIED.
For every natural phase and every bounded finite source, the original splice preserves junction length.
Its exact terminal projection forces tail4/13 at phase0 modulo6, tail1/10 at phases2,4, and zero low exit at odd phases.
Exact odd and even terminal recurrences retain the actual carries.
Three consecutive full splices starting at phase0 force terminal values5,10 at phases1,2.
A phase0 source whose next terminal is5 has preceding coefficient1 or10.
At odd phases, the complete original splice is equivalent to its actual two-port conditions and normalized interior sum.
At even phases for nonempty sources, it is equivalent to the actual tail condition and shifted normalized interior; the left boundary is automatic.
The existing W14 paper gauge mechanism is formalized here: terminal4/13 with preceding1/10 gives the same full next junction component.
No source equality, returned junction, V-block peeling, finite-width exclusion, or decimal witness follows.
No new solver or search coverage; the concrete72-phase construction remains unresolved.
Lean: `lean/P196/Boundaries/V3Junctions/JunctionTail/`; registry: `lean/registry.d/boundaries/v3-junctions/junction-tail/V3JunctionTail.json`.
Exact premises, W14/N28 attribution, and verification: `reports/bands/three-cell-junctions/right-boundary-dynamics.md`.

# Exact W20/V3 junction closure
Label: LEAN-VERIFIED.
For the imported rec0/W20/V3 backgrounds, every natural phase reduces exactly modulo 24.
Every bounded finite junction satisfies all non-junction checks of the original MovingWall edge.
The full edge accepts exactly when its complete junction splice equals `U_next ++ J_next ++ V_next`.
A bounded 72-phase junction sequence satisfying those splices and `J72 = J0` passes the original cycle checker.
Its exact ledger is length 72, sumA 144, sumK 150, and both minimum counters 2.
Thus outer gain is 0 and inner gain is 6; every starting counter pair at least `(2,2)` gives a positive ordinary decimal Lychrel seed.
No returning junction sequence is supplied; no finite-return-to-cycle implication is asserted.
There is no concrete decimal witness or conclusion about 196.
Lean: `lean/P196/Boundaries/V3Junctions/JunctionClosure/`; registry: `lean/registry.d/boundaries/v3-junctions/junction-closure/V3JunctionClosure.json`.
Exact premises, source reuse, and verification: `reports/bands/three-cell-junctions/complete-junction-closure-obligations.md`.

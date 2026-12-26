# MixedSixAfterTenPhysical: explicit arithmetic proof repair R1

Status: SOURCE_REPAIR_NOT_RUN. The original failed compile is preserved. No resource, interface, dependency, native, or active-control change is made by this repair.

## Original evidence

Run51986196733/job160733731527 published original Git-readable evidence47422e51fd2132c75ce5a8d1ec3b8160e7b50477. The exact failed source is56d4561c0ebecb75591822df7620a83f6f14bb0e,6502 bytes,SHA256 df10f696678351ae5b9924953b7eb3275162ac3e242df11ee1542d3aa00d3fb7. The exact original text log is2e1ba2f551e46f280e55f66b41b8173837ab329f,2029 bytes,SHA256 50e990444cd08bbc24bb79a93fecc849437d90026cff6dcb343c6dc08e654d98. It reports omega failures at old lines74 and82, then the three branches at old line132. No accepted-prefix proof is rerun.

## Three proof-only changes

1. After the existing L-row no-overflow law and exact L-to-K map rewrite, expose its result with the explicit type `q 3 0 = 2*q 2 0 + carry (q 2) (W 2-1)`. The existing bound q3(0)≤9 then gives q2(0)≤4 by nonnegativity. This is a type ascription of the already derived lLaw, not a new scalar proof.

2. After the existing growing-P outer law and exact P-to-L map rewrite, expose its result with the explicit type `q 2 0 + 10*carry (q 1) 1 = q 1 0 + 1`. Together with the unchanged carry bound≤1 and the L cap≤4, the existing omega call gives q1(0)≤13.

3. Give both raw return projections explicit types at the identical q and actual P state: `q 1 i+6=q 2 i+9*P.high`, and `q 2 i=11 ∨ q 2 i=12 ∨ q 2 i=14`. At the retained last-column case, old P.high=1, so the three retained alternatives yield P inputs14,15,17. The existing lower bound14, admissible symmetry and outer cap13 complete the original room contradiction.

The observed diagnostics contain separate arithmetic atoms without these needed shared relations. The repair makes the intended scalar terms explicit for omega; it does not change any equation's mathematical content. Native compilation remains necessary to verify the repaired elaboration.

## Preservation

All three declaration names/order, both complete theorem headers, the entire result predicate, all11 public arguments, the complete full11 audit cc0414ca2ed9e20b18a3d48c076db1ba3a1789d0, imports, options, default limits, original suppliers, every lower branch and final whole-return tuple remain literal. Only three recorded proof spans change. Their complete inverse restores the original source byte for byte. Removing those spans leaves the identical6289-byte outside text, SHA256 a5fdaeba3c731637b30cbcb1d1a177d0acc43e0ddc6c19fc5d97d02bd40b3a96.

The exact primary Foundation source and selected raw-parent source are bound in the repair. Existing public no-overflow/overflow/carry APIs and the complete raw P-correlation/L-union return are reused. No proof of an accepted supplier is executed or replaced. The original individual acceptances in the preceding native prefix remain root's original-intake responsibility.

All new source and artifact readbacks are exact. The36 bounded construction/source checks are source checks only. No compiler, checker, imported-type audit, runtime, workflow, ref, original object/archive payload or accepted replay was invoked. P196 remains UNDECIDED.

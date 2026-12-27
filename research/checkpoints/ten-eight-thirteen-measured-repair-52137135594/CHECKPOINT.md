# Measured10813 repair

SOURCE ONLY; compilation pending. P196 remains UNDECIDED.

The actual failed run52137135594 is preserved at50d0ea05e4031d67351d1721e4501581bc754c5e. Its accepted174 module is reuse-only. This repair renames the unused private premise hb to _hb and replaces unconstrained `subst b` with `rw [hb1] at hr2 rl3 rh2`. The intended b=1 specialization is explicit and rl3 survives for the width-six clause and final carry list. Both complete public and imported-audit types remain identical (1617 UTF-8 bytes). No axiom, theorem premise, import, algorithm, compiler option, resource limit or full audit changes.

The complete before/after/audit bytes and two literal frames are in REPAIR_INPUT.json. Evaluate verifyRepair(input) from verify_repair.js to reproduce ten source-structure checks; this does not invoke Lean. Actual source pair: 4f1ee91de3bb22a46a749b4150014070105bb94b. Independent source/API review and native compile/replay/full-type audit remain required.

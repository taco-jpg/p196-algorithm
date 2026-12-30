# P8SharpShield

**LEAN-VERIFIED.** Formalizes the previously paper-only two-inlet protected-prefix argument of `reports/Agent1P8Ref80Lift.md`, using the published `P8UniversalPump` ordinary-decimal semantics.
The actual inward high carry is proved to be 0 or 1; both branches, canonical leading digit and overflow shift are retained. No centre sampling supplies a universal premise.
The kernel-checked 160-step shield retains one rec0 tile at every phase for every bounded finite centre and every initial reserve q>=8, including empty or nonsymmetric centres.
Complete raw returns at q8→q10 and q160→q162 are equivalent for the same centre. A genuine return at q8 supplies a positive ordinary decimal Lychrel seed with every intermediate step safe.
The explicit returning-centre premise remains unproved. No decimal witness, conclusion about 196, or disproof of decimal existence is supplied.
The smaller raw word does not reduce the existing `tsat.py` formula: its known-prefix elimination already removes the extra reserve; no unchanged solver run was repeated.
Proofs: `lean/P196/P8SharpShield/`; registry: `lean/registry.d/P8SharpShield.json`; full statement and attribution: `reports/P8SharpShield.md`.

# Measured clock-context proof repair

Run52314574622/job161793411750 passed preflight and restored126 accepted dependencies, then failed the first compile. Lean reported application type mismatches at original source808:39 and813:51 while Omega generated arithmetic proof terms involving irrelevant nested existential projections from hR. No module or endpoint was accepted.

The correction introduces two private Nat-only lemmas for the clock equalities and strict clock bounds. The large frontier proof uses their explicit projections. Width bounds use direct Nat addition/transitivity and equality transport. All two public theorem types, both full growing/nongrowing alternatives, every canonical witness and carry vector, all prior private theorem bodies, imports, and the complete audit are unchanged. Six reversible frames recover the exact failed source. This is source-only until a fresh native compile, same-object kernel replay, full-type audit and approved-axiom audit succeed.

The original transcript remains closed: one original acquisition, one wrapper entry, one generic validator entry, zero archive transfers. Original196 remains undecided.

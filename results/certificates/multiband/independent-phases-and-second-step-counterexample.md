# Independent-phase checker and the complete second-step counterexample
**Label: LEAN-VERIFIED**
Source: `reports/certificates/return-guards/satisfiability-and-thresholds-paper.md`, section7 mathematical claims.
The exact literal two-band successor, actual clock, both phase updates and finite palindrome equivalence are proved for independent legal phases.
All three raw trims and both guarded physical-length updates construct the original ordinary step.
A finite list checker tests both phase updates, exact trims, every local safety condition and the original lower-bound inequalities.
From an explicit first-state ordinary realization, the checker derives every later representation and all-time safety starting at `step(n)`.
Every `(2,4,[10],[],[])` family word has a positive canonical realization and is outside all legal complementary templates with both protected bands present.
For all original band lengths at least2, the first ordinary output has units digit0 and leading digit1 and is nonpalindromic.
Its exact pair word is `(4,8,[1,3],[6],[8])` with lengths reduced by1; every coefficient is at most8, so the second ordinary output is a palindrome.
The displayed seed and first two additions are kernel-checked; the separate1000-step computational control is not claimed.
Lean: `lean/P196/Bands/MultiBand/IndependentPhases/` (4 modules,23 endpoints); registry: `lean/registry.d/bands/multi-band/independent-phases/IndependentPhases.json`.
Details: `reports/certificates/multiband/independent-phases-and-second-step-counterexample.md`; no accepted cycle or decimal Lychrel witness is supplied.

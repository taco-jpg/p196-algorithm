# PaperEvenProfiles — ordinary complete-profile parity
LEAN-VERIFIED: REPORT_207 §§4–5 and REPORT_220 Theorem 5.
The profile contains every mirrored digit sum, with a doubled middle digit at odd width.
Without overflow, even successor coefficients are exactly equal mirrored output digits.
Consecutive even profiles force the actual reverse-and-add output to be palindromic.
For an even source profile, an even successor is equivalent to every coefficient being at most eight, and to palindromic output.
An even nonpalindromic target requires actual overflow and exterior source coefficient 9, 11, 13, 15, or 17; coefficient nine forces the last incoming carry to be one.
Canonical-representation independence, exact successor width, integer-step semantics, and arbitrary-time orbit corollaries are included.
Actual finite orbit counts satisfy the width and adjacency budgets; a repeated endpoint even-profile predicate gives E ≤ width increase and 2E ≤ period.
No infinite nonpalindromic orbit, template witness, or decimal Lychrel existence is asserted.
The three-run escape classification and sharp examples elsewhere in REPORT_207 are outside this bundle.

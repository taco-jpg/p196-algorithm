# W38 target statement

**Review status (2026-12-23): precise historical paper target; the companion all-width proof requires scope review.** [CELL_REPORT.md](CELL_REPORT.md#exact-search-space-accounting) corrects its false midpoint-only odd-centre reduction. The recorded finite junction screen and the separate all-width lifting argument are distinct obligations.

Fix the rooted decimal p12/m9 phase-0 pairword family

P(q,k;J,U,C) = H ++ C ++ reverse(H), where H = B ++ W^q ++ J ++ U^k,

with B and W the published phase-0 words, U=(9,16,2), |J| in {3,4}, and C any legal palindromic odd coefficient centre of length 3, 5, 7, 9, 11, or 13. The exact claim tested is that for every independent q,k>=20, the 120-step decimal reverse-and-add image fails to preserve the prefix B W^q, so the required epoch map cannot close or cycle in this cell. This is not a global no-go and not a decimal Lychrel existence claim.

**Current evidence status:** the all-width/arbitrary-centre claim above is a paper claim requiring proof review. The recorded exhaustive J screen fixes C=[0,16,0] at four diagonal widths; selected R30 symbolic calls use qmin=kmin=512. The 30-overflow alignment count is not a proved 120-step dependency radius. See [CELL_REPORT.md](CELL_REPORT.md) for the preserved computation, parity correction and exact proof gap. No counterexample to the target is asserted here.

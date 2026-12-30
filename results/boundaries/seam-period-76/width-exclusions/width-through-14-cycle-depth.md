# N76SeamChainDepth — no N76 seam family of width at most 14 closes a cycle

<!-- organization:coverage start -->
> **Later scoped findings:** [N76SeamChainWidth17](width-through-17-chain-exclusion.md). The original observations and bounds below are retained as history; their proof status is not upgraded.
<!-- organization:coverage end -->

Label: COMPUTED. Exhaustive C++ search for seam width <= 6; CaDiCaL (python-sat) for widths 3..14, UNSAT answers without checked proof certificates. Not Lean.
Scope: the decimal N76 fixture of `lean/P196/SeamPeriod76/AssemblyModEleven/Data.lean` (rec0/U20/V3, displacement 10), original phases t = 0, 1, ...; seam width = `(Q 0).length`, coefficients 0..18.
Setup: by `N76DeterministicSuccessor` a seam's successor is determined and keeps its width, so D(w) = the largest number of consecutive original edges t = 0, 1, ... that `mwedgeOK 10` accepts for some seam of width w (19^w candidates).
D(w), w = 0..13: 1, 1, 1, 3, 6, 7, 11, 13, 14, 15, 18, 21, 24, 25. Exhaustive search covers w <= 6, SAT covers w >= 3, and they agree on 3..6; D(4) = 6 agrees with the Lean theorem `N76WidthFourExclusion`.
Width 14: no seam has 76 consecutive accepted edges (one UNSAT call, 481 s). D(14) itself was not computed.
So the hypothesis of `N76CycleLift` (the first 76 original edges accepted, seams indexed mod 76) fails for every seam width <= 14: `N76CycleLift` yields no decimal Lychrel number from a seam family that narrow.
Checks: `mw.py`, a Python mirror of the checker, matches ordinary big-integer reverse-and-add on 300 random (phase, seam) cases; every SAT chain was re-checked edge by edge with it.
Measured: a uniformly random width-30 seam passes one original edge with probability 0.026..0.251 depending on the phase (2*10^5 samples per phase); the product over the 76 phases is 10^-67.2.
Not claimed: widths >= 15 (UNDECIDED), other fixtures (N152, N228, T72, other displacements), any Lean statement, anything about 196.
Reproduce: `calculation/boundaries/seam-period-76/successor-chain-depth/README.md` (about 20 minutes in total).

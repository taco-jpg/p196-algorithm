# N76SeamChainWidth17 — no N76 seam of width at most 17 has 76 consecutive accepted edges
Label: COMPUTED (CaDiCaL 1.5.3 through python-sat; UNSAT answers carry no proof certificate; nothing here is Lean-checked). Exclusion only: no certificate, no decimal witness, nothing about 196.
New: widths 15 and 17 have no seam in {0..18}^W with accepted original edges at phases 0..75 (UNSAT at d = 76; 531 s and 1914 s on a shared 2-core container). Width 16 is also UNSAT at d = 76 (788 s), consistent with D(16) = 33 of `N76SeamChainSAT`.
With `N76SeamChainDepth` (exact D(w) for w <= 13, width 14) and `N76SeamChainSAT` (D(14) = 36, D(16) = 33): no seam of width <= 17 has 76 consecutive accepted original edges, so the hypothesis of `N76CycleLift.lychrel_from_first76_variable` fails at every seam width <= 17, already without the closure Q 76 = Q 0.
Scope: base 10, the N76 fixture of `N76AssemblyMod11` (rec0/U20/V3, displacement 10, original moving trims), edges counted from phase 0, seam entries 0..18 (forced by acceptance), widths 15, 16, 17 here.
Reduction: LEAN-VERIFIED `N76Construction.accepted_iff_nextSeam` (accepted iff `seamGuards` and the successor is `nextSeam`); the checker used is a hand port of those Lean definitions, not Lean-checked.
Checks: the port agrees with a direct port of `mwedgeOK` on 15120 edges, accepted edges satisfy exact big-integer reverse-and-add, it accepts the LEAN-VERIFIED `N76TenEdgeChain` family and finds no width-4 seam with 7 edges (`N76WidthFourExclusion`; D(4) = 6 tight).
Checks: SAT thresholds D(w) = 3,6,7,11,13,14,15,18,21,24,25 for w = 3..13 equal those of `N76SeamChainDepth` (independent encoder); every SAT model is replayed through the port.
UNDECIDED: widths >= 18 (the width-18 run at d = 76 had not finished when this was written; `N76SeamChainSAT` has a width-18 seam with 37 accepted edges; D(w) is not monotone: D(14) = 36 > D(16) = 33).
Not claimed: any Lean statement, any proof certificate, other fixtures (N152, N228, T72), other displacements or bases, the decimal conjecture, 196.
Code, exact scope, reproduce commands: `calculation/boundaries/seam-period-76/width-through-17-survival-exclusion/README.md`.

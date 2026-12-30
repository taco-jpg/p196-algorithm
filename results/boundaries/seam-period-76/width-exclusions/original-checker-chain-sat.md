# N76SeamChainSAT — accepted-edge chains of the original N76 seam checker

<!-- organization:coverage start -->
> **Later scoped findings:** [N76SeamChainWidth17](width-through-17-chain-exclusion.md). The original observations and bounds below are retained as history; their proof status is not upgraded.
<!-- organization:coverage end -->

Labels: COMPUTED (CaDiCaL on a carry-explicit encoding of `nextSeam`/`seamGuards`; UNSAT answers carry no proof certificate; nothing here is Lean-checked) or UNDECIDED, as marked.
Scope: original N76 fixture of `N76DeterministicSuccessor`, seam width W (entries 0..18), consecutive accepted edges counted from original phase 0.
COMPUTED, width 18: an explicit seam has 37 consecutive accepted edges (phases 0..36); the guard at phase 37 fails for it. Witness `calculation/boundaries/seam-period-76/carry-explicit-chain-sat/witnesses.json`, replayed by a literal Python port of the Lean checker and by exact big-integer reverse-and-add (296 checks, 0 failures).
COMPUTED, exact maximum number of consecutive accepted edges from phase 0: W=1..6 give 1,1,3,6,7,11 (exhaustive over all 19^W seams); W=8,10,12,14,16 give 14,18,24,36,33 (SAT at K, UNSAT at K+1). W=4 agrees with LEAN-VERIFIED `N76WidthFourExclusion`.
COMPUTED consequence (uses LEAN-VERIFIED `N76CycleLift`, which needs 76 accepted edges that close up): no N76 cycle exists at W in {1..6,8,10,12,14,16}. Widths 7,9,11,13,15 and all W>=17 were not run.
COMPUTED, width 12: from every start phase the exact maximum lies in 22..29 (74 of 76 phases exact, 2 hit a 60 s limit); table `sweep_w12.txt`.
UNDECIDED: whether width 18 (or any W>=17) has 76 accepted edges or a closed cycle; the width-18 instance for 38 edges was not finished.
Model checks: literal port and carry-explicit model have identical survival histograms over all 19^W seams, W<=5; 971 fixed-seam CNF differential tests at W=14,16,18, 0 mismatches.
Missing-lemma contribution: no step toward a decimal certificate. It fixes chain-length limits for the listed W and shows that 37 accepted edges exist at width 18, so a width-18 exclusion cannot rest on chain length before edge 38.
Not claimed: no accepted cycle, decimal witness, Lean proof or UNSAT certificate.
Code, tables and reproduction commands: `calculation/boundaries/seam-period-76/carry-explicit-chain-sat/README.md`.

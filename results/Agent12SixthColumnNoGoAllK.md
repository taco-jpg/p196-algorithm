# Agent12SixthColumnNoGoAllK

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperAdjacentOnes](../lean/registry.d/PaperAdjacentOnes.json). See the [statement-level coverage evidence](../reports/PaperProofCoverage.md) and [remaining obligations](../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF:** For every k>=1, the base-10 canonical-root position automaton with exact time-rooted overflow word g=(11000)^k admits **no time-closed six-spatial-column path**. Consequently the reachable spatial graph for each of these time periods has no directed SCC cycle at any spatial width.
This follows from a complete finite two-layer transfer: all closed fifth-column paths have their block-boundary (fourth,fifth) state in the three-state cyclic set {(9,9),(15,0),(15,9)}. The complete possible sixth-column transfer restricted to these states has 25 participating states, 54 state pairs, 104 exact coefficient/carry paths, with **9 sources, 16 targets, and no source-target overlap**. Thus not even two consecutive 5-time-block sixth-column transfers can occur, and no closed walk exists for any k.
**COMPUTED (exhaustive, uncapped finite transfer):** 182 fourth-column paths, 2874 fifth-column paths, 266 fifth graph states/846 weighted pairs, exactly one cyclic fifth component of size 3, 8 compatible boundary path realizations. Independent literal time-step three-coefficient DP verifies zero six-column closed histories k=1..8. Mandatory full-SCC b9/b13 controls reproduce 956310/250302 states and 7/5 SCCs.
Source and independent checks: `calculation/decimal_frontier/sixcol_allk/{sixcol_transfer.py,sixcol_whole_time.cpp,full_scc_controls.cpp}`; full proof and exact commands: `reports/Agent12SixthColumnNoGoAllK.md`.
Run `python3 calculation/decimal_frontier/sixcol_allk/sixcol_transfer.py`; compile both C++17 files with `c++ -O2 -std=c++17`; run `sixcol_whole_time 8` and `full_scc_controls`.
**Not claimed:** absence of a decimal Lychrel number, absence of other overflow schedules, existence of any centre, a statement about 196, or Lean verification. The no-go concerns only time-rooted g=(11000)^k for all k>=1.

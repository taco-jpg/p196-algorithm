# Complete decimal first-column forbidden-factor basis

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperRootFactorBasis](../../../lean/registry.d/automata/root-languages/root-factor-basis/RootFactorBasis.json). See the [statement-level coverage evidence](../../../reports/verification/paper-coverage/automaton-family-statement-audit.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**COMPUTED (exact finite graph, no cap reached):** The base-10 canonical-root coefficient automaton has exactly 13 substring-minimal words with no legal trajectory from any starting coefficient in 0..18:
`1101`, `1111`, `11001`, `100000`, `10000100`, `10000110`, `11000111`, `1000010100`, `1000010110`, `1100010111`, `11000101010`, `100001010110`, `110001010111`.
**PAPER PROOF of exhaustiveness:** A word is substring-minimal dead precisely when its proper prefix and suffix are both live. The finite subset-pair transition graph for those two conditions has 42 reachable nodes, with 8 killing edges. Exactly 21 nodes can reach a killing edge, and their induced directed graph is acyclic. Enumerating all paths from the initial two nodes to killing edges gives exactly the 13 words, at every length.
**COMPUTED (exact weighted automaton):** The 27-state Aho matcher for all 13 cyclic forbidden factors, with a weight bound `2G<=p`, gives complete all/primitive necklace counts at each p=1..32 via weighted closed walks, Burnside and Mobius (see CSV).
At p=16 the filter leaves 96/2,463 density-admissible necklaces; p=24 leaves 2,269/405,986; p=32 leaves 64,250/76,501,983 (primitive: 64,154/76,499,520).
**Independent checks:** direct enumeration of every binary *linear* word of lengths 1..16 (131,070 words) matches the 13-factor dead-word classification; direct necklace enumeration matches every p<=15, and the predecessor first-column recurrence reproduces the prior base-9/base-13 automaton controls in separate full-SCC runs.
**Reproduce:** `python3 calculation/periodic/decimal-exteriors/census/py/factor_basis.py --pmax 32 --brute-upto 15 --csv /tmp/basis32.csv`; compare with `calculation/periodic/decimal-exteriors/census/factor_basis_32.csv` (standard library only).
**Scope:** this is a necessary first-position filter, not a complete exterior/centre census, no decimal certificate and no Lean verification.

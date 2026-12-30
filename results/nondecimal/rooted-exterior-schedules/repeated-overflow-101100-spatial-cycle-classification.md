# Agent16F2RepeatedSecondNoGo

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperRepeated101100Exterior](../../../lean/registry.d/PaperRepeated101100Exterior.json). See the [statement-level coverage evidence](../../../reports/verification/paper-statement-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF + COMPUTED (exhaustive, no cap).** For all integers `k>=1`,
`b>=2`, and time rotations of `(101100)^k`, the exact `bauto3`
canonical-root position automaton has a reachable cyclic spatial SCC
**if and only if `b=4`**. The prior all-`k` first-column theorem
excludes every base other than 4,5,6. For b5/b6, two independent
uncapped exhaustive six-step second-column transfer calculations prove
that no time-closed second-column path exists at any multiplier `k`:
all mode-labelled transfer graphs are acyclic in all six phases.
The published base-4 reachable cyclic SCC lifts by temporal repetition.
Complete exact equations, checked tables, and proof:
[repeated overflow 101100 spatial cycle classification](../../../reports/nondecimal/rooted-exterior-schedules/repeated-overflow-101100-spatial-cycle-classification.md).
Reproduce including independent checkers and base9/base13 controls:
`bash calculation/decimal_frontier/lattice_formats/code/reproduce_second_column_transfer.sh /tmp/a16`.
No other overflow word, centre, decimal Lychrel number or 196 claim.

# Agent16F2Repeated101100

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperRepeated101100](../../../lean/registry.d/PaperRepeated101100.json). See the [statement-level coverage evidence](../../../reports/verification/paper-statement-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** For every integer `k>=1`, every integer base `b>=2`, and
all six cyclic phases of the overflow word `g=(101100)^k`, a temporally
closed *canonical-root first-spatial-column* history exists **iff**
`b∈{4,5,6}`; in each of these three bases there are **exactly `4^k`**
distinct admissible carry histories. Every coefficient word repeats the
same six-step block. No higher temporal multiplier yields a new base class.

**COMPUTED** controls: an independent weighted six-step transfer graph
checks all rotations, bases 2..100, `k=1..8`; a separate constructive
checker replays cases through `k=1000` and all rotations.
Proof and reproducibility: [repeated overflow 101100 root histories](../../../reports/nondecimal/rooted-exterior-schedules/repeated-overflow-101100-root-histories.md) and
`calculation/decimal_frontier/lattice_formats/code/reproduce_repeated_101100_transfer.sh`.
This is not a full spatial SCC, a base-10 Lychrel certificate, or 196.

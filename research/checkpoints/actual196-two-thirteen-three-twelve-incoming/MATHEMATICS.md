# Actual196 terminal [2,13,3,12] incoming history

Status: SOURCE_ONLY_UNCOMPILED. P196 remains UNDECIDED.

For every Canonical (orbit 196 k) d W with W >= 5 and exterior column sums [2,13,3,12], the draft endpoint constructs the same immediate actual predecessor at k-1, at the same width W. Its prefix is [1,6,11,15]; the low carry prefix is [0,0,0,1,1] and the high carry prefix is [0,0,1,1,1]. The complete nextColumns relation is retained for every i < W.

A growing predecessor has first source column11 and first low carry1. Its second output is (x+1)%10 + (11+b)%10 with b <= 1, so it is at most11, contradicting target13. In the nongrowing case, the four scalar carry equations uniquely give (x,a,b) = (1,0,0), (6,0,1), (11,1,1), (15,1,1). The Lean proof uses these equations directly via omega; it does not import the JavaScript computation as an axiom.

This extends beyond v1_minimal_review's saved69 local rows, whose u0=1 arm terminates at [2,13,3,12]. The reservation and split were confirmed in Issue505. The generic three-step actual-clock composition is drafted below. Its attachment to the full parent frontier remains open. The subsequent inverse of [1,6,11,15] has ten local carry rows, recorded here as computational evidence only. It is not a complete realization or return proof.

Files include the entire Lean source, full-type imported audit, exact local enumeration program and output, scalar cases, and current proof obligations. Twelve private representation/carry utilities are copied literally from the pinned frontier source and retain their uncompiled status. The existing accepted Foundation APIs are used directly. This module is outside the frozen seven-module native cohort.

## Same-clock three-step bridge

The second endpoint actual196_ten_twelve_sixteen_nine_clock_frontier retains all three actual predecessors at k-1,k-2,k-3 at the same width W. Its full raw type is2279 bytes with nine callers. The original terminal declaration is literal to4b323. Head10 excludes growth at the first step by second-output<=9 versus12. At the second step, growing head5/second6/third8 force source third7 or16; the fourth reflected contribution>=6 contradicts4. Both nongrowing profiles reproduce the already recorded local rows without a new graph enumeration. All21 current source checks pass; compilation remains pending. Applying this endpoint to SAME e0 at k-7,width W-3 under u0=1 remains open, as does the uniform earlier obstruction.

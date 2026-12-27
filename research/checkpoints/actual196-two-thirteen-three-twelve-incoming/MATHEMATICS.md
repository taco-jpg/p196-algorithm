# Actual196 terminal [2,13,3,12] incoming history

Status: SOURCE_ONLY_UNCOMPILED. P196 remains UNDECIDED.

For every Canonical (orbit 196 k) d W with W >= 5 and exterior column sums [2,13,3,12], the draft endpoint constructs the same immediate actual predecessor at k-1, at the same width W. Its prefix is [1,6,11,15]; the low carry prefix is [0,0,0,1,1] and the high carry prefix is [0,0,1,1,1]. The complete nextColumns relation is retained for every i < W.

A growing predecessor has first source column11 and first low carry1. Its second output is (x+1)%10 + (11+b)%10 with b <= 1, so it is at most11, contradicting target13. In the nongrowing case, the four scalar carry equations uniquely give (x,a,b) = (1,0,0), (6,0,1), (11,1,1), (15,1,1). The Lean proof uses these equations directly via omega; it does not import the JavaScript computation as an axiom.

This extends beyond v1_minimal_review's saved69 local rows, whose u0=1 arm terminates at [2,13,3,12]. The reservation and split were confirmed in Issue505. Connecting the earlier [10,12,16,9] and [5,6,8,4] local rows to this new full actual-clock endpoint remains a separate composition obligation. The subsequent inverse of [1,6,11,15] has ten local carry rows, recorded here as computational evidence only. It is not a complete realization or return proof.

Files include the entire Lean source, full-type imported audit, exact local enumeration program and output, scalar cases, and current proof obligations. Eleven private representation/carry utilities are copied literally from the pinned frontier source and retain their uncompiled status. The existing accepted Foundation APIs are used directly. This module is outside the frozen seven-module native cohort.

# SixThreeFourteen: four SAME predecessors

## Exact statement

The Foundation-only module `SixThreeFourteenFourPredecessorProfile` contains one public theorem, `actual196_six_three_fourteen_four_predecessor_profile`. Its nine callers retain the SAME `Canonical (orbit 196 k) d W`, `4 ≤ k`, `4 ≤ W`, 和 exact columns `[6,3,14]`. The conclusion derives `7 ≤ W` 和 four actual canonical predecessors. This is a necessary-history relation, with no occurrence or exclusion claim.

| Row | Time | Width | Prefix | Forward clock | Low cuts | Reflected cuts |
|---|---|---|---|---|---|---|
| r | k-1 | W | [3,1,17] | NG | [0,0,0,1] | [0,0,1,0] |
| s | k-2 | W | [1,10,18] | NG | [0,0,1,1] | [0,1,1,0] |
| u | k-3 | W-1 | [10,18,18] | G | [0,1,1,1] | [1,1,1,h] |
| v | k-4 | W-1 | [5,9,9] | NG | [0,0,0,0] | [0,0,0,0] |

Here `h ≤ 1` is the actual depth-three reflected carry of u. Every row retains eight fields: canonical orbit identity, admissibility, its forward clock, exact next width, all-column equality to the next SAME row, prefix, low cuts, 和 reflected cuts. The public conclusion contains all 32 fields.

## Four local pulls

Growth into [6,3,14] would force old head15. Its delayed second contribution is at least5, already larger than the required second3. The incoming clock is therefore NG. The exact NG cells give first3, second1, 和 third17, with low0001/high0010.

Growth into [3,1,17] would force old head12, whose delayed second contribution is at least2. This conflicts with second1. The NG cells then give [1,10,18], low0011/high0110.

The next row begins1. The exact private `nongrowing_impossible` declaration from accepted OuterOne rules out NG on this same admissible predecessor. In growth, the old head is10 和 low1=1. Second output10 forces reflected1=1, old second18, 和 low2=1. Third output18 then forces reflected2=1, old third18, 和 low3=1. The depth-three reflected carry remains free. Both new G scalar proofs split the actual reflected bit into 0/1 before reducing its delayed remainder; the failed OneNineSeven helper is absent.

Growth into [10,18,18] would force old head9, low1=0, 和 reflected1=1. The delayed second contribution is therefore0, leaving a single remainder bounded by9; second18 is impossible. NG gives [5,9,9] with all displayed low 和 reflected cuts zero.

All local cases retain the complete digit bound, both quotient equations, 和 the emission equality. The x=9 carry corner is never removed by an extra assumption. Its feasibility is decided by the exact target cell, rather than by a blanket mixed-carry restriction.

## Width 和 time

Width4 is excluded by reflection on the original target: its second 和 third sums would coincide, contradicting3 versus14. After the first NG pull, the SAME predecessor r has width W. Width5 would make its third sum17 central, contradicting the even-center clause of Admissible. Width6 would identify low carry3=1 with reflected carry(W-3)=0. Consequently W≥7 is derived before the later predecessor adapters are invoked.

The existing exact width-five actual-predecessor adapter is reused without strengthening the caller. Four canonical transport applications occur at k, k-1, k-2, 和 k-3. The hypothesis k≥4 supplies their positive times, including the final request. Canonical value uniqueness supplies every complete nextColumns join. The width bound is sufficient; optimality is not claimed.

## Reuse 和 status

Nineteen private declarations are copied literally, with complete origin pins 和 bodies in REUSE_AND_DEPENDENCY_BINDINGS.json. The module imports Foundation alone. The accepted OuterOne public endpoints supply inequalities, rather than the required full predecessor/cut relation, so the exact private outer-head declarations are copied transparently. The immediate ThreeFour, ElevenOne, 和 TenFour donors are identified separately from their historical native evidence.

There are five new scalar proof declarations 和 four new local profile proofs. No scalar census was executed. The author checker performs 79 static/API checks, with zero failures, 和 does not run Lean. One initial checker endpoint omitted the separator space before `:=`; its parser-only correction is recorded. Source 和 audit bytes did not change.

Both source/audit files have complete immutable readbacks. The full audit repeats the literal public type, applies all nine callers, 和 prints axioms for the one complete FQN. Genuine independent review 和 native verification remain pending. The separate Incoming [6,3,9] lane 和 the accepted [6,8,9] result remain unchanged.

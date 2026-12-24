# Word-guard DFS refinement

Status: SOURCE_ONLY_UNCOMPILED. Seven complete intended contracts; no Lean process, kernel replay or acceptance claim.

## Concrete gap

The existing DFS source uses UInt64 leaf addition but prunes with the Nat feasible decision. WordHorizon establishes feasible64 equality for a bounded assigned prefix. This module substitutes the literal word-mask guard at every recursive node, then transports the existing DFS count statements. Neither per-node guard equality nor a final search equality is an input premise.

## Complete argument

FixedBound E a digits says every index below a lies in 0..2*b-2. For a legal branch digit d, putDigit changes only index a. Its new prefix through a+1 remains bounded: indices below a retain their old bound; index a receives d. The branch enumeration has d<2*b-1; base>=2 derives the required d<=2*b-2.

Induction on remaining depth compares the two exact UInt64 sums. Every summand retains the original choiceAllowed parity condition. The child's preserved prefix bound lets feasible64_eq derive that child's guard equality from the SAME base bounds, original frozen-cell bounds 和 future FrameLegal assumptions. The induction hypothesis equates the child's complete recursive count. A pointwise UInt64-sum congruence finishes the step. No other branch is omitted. Depth zero returns one in both models.

The entry test is also replaced, including when assigned already fills the requested width. searchWordLeaves64_eq uses the proved root guard equality 和 whole recursive equality. The existing searchLeaves64_toNat yields the exact count modulo UInt64.size. These equalities include H=0.

Only the zero-to-empty equivalence additionally assumes searchLeaves<UInt64.size. Concrete nonzero 和 exclusion then reuse the original retained-continuation theorem; PrefixFits supplies the required initial frozen-cell 和 prefix bounds. Every legal frame, SAME concrete step, initial prefix 和 no-wrap premise remains explicit. There is no constructed continuation or original196 orbit assertion.

## Verification boundaries

Direct imports are frozen WordHorizon source df712b50 (original module compile/replay/type stages passed; combined40 audit pending) 和 frozen DFS source282ec74e (uncompiled). This module is not appended to either current gate. It requires independent source review, strict compilation, official SAME-object replay 和 all seven explicit expected types/axiom checks.

C++ parsing, signed integer arithmetic, arrays, mutation/call-stack execution, visited-counter behavior, termination of an actual run, covered offsets/partitions, physical lattice/carry/growth correspondence 和 original196 all-time entry remain separate. UInt64 overflow is retained; zero without no-wrap is not an emptiness certificate.

# Incoming (1,7,11) fourth-column lower bound

Status: complete excluded Lean source with three explicit imported type audits; NOT COMPILED or accepted yet. The computational cross-check is supporting evidence only.

## Exact scope

Module/namespace: P196.Actual196NongrowthAdjacency.Incoming1711FourthLower.

canonical_output_fourth_ge_four takes the SAME original n, canonical digits d at width W, canonical digits e of step n at width L, 3 ≤ L, and columnSum e L at indices 0,1,2 equal to 1,7,11. It concludes 4 ≤ columnSum e L 3. No final palindrome, future carry path, independently chosen predecessor, or first-hit hypothesis is used.

Other public declarations are output_fourth_ge_four for an admissible physical input and numeric_after_one_fourth_ge_four for a positive seed n at t ≥ 1. Complete intended types are separately expanded in ImportedAudit.lean.txt. The overflow arithmetic helper is private.

## Argument

Let q be the original admissible pair word of width W, c_i=carry q i, and h_j=carry q (W-j). Accepted symmetry excludes target widths three and four because 1≠11 and 7≠11. The target width is at least five, and the original width is at least four.

An actual nongrowth successor has outer coefficient at least two. Thus outer coefficient one forces growth, q_0=10 and c_1=1. The actual reflected carry and second emission give h_1=floor((q_1+h_2)/10) and 7=(q_1+1) mod10+h_1, hence q_1=6 or15.

The third emission uses the SAME reflected carry h_2:
11=(q_2+c_2) mod10+(q_1+h_2) mod10,
where c_2=floor((q_1+1)/10) and h_2=floor((q_2+h_3)/10).
Splitting q_1=6/15 and h_2=0/1 forces q_2=5 or14.
Since h_3∈{0,1}, the delayed digit (q_2+h_3) mod10 is5/6 or4/5. The fourth output coefficient is this delayed digit plus a nonnegative low digit, so it is at least four.

Canonical transport obtains the actual output representation via representation_next and accepted canonical_columns_agree. It derives L≥5 before comparing index3. The numeric theorem uses the actual predecessor orbit n (t−1), its positive canonical representation, and the exact orbit_add identity.

## Independent local arithmetic check

Eight tuples satisfy the local scalar equations:

| q1 | q2 | h1 | h2 | h3 | c2 | delayed |
| --- | --- | --- | --- | --- | --- | --- |
| 6 | 5 | 0 | 0 | 0 | 0 | 5 |
| 6 | 5 | 0 | 0 | 1 | 0 | 6 |
| 6 | 14 | 0 | 1 | 0 | 0 | 4 |
| 6 | 14 | 0 | 1 | 1 | 0 | 5 |
| 15 | 5 | 1 | 0 | 0 | 1 | 5 |
| 15 | 5 | 1 | 0 | 1 | 1 | 6 |
| 15 | 14 | 1 | 1 | 0 | 1 | 4 |
| 15 | 14 | 1 | 1 | 1 | 1 | 5 |

These are locally compatible tuples, not complete finite physical witnesses. Reproduction code and exact JSON output are retained.

## Dependencies and relevance

Only direct import: accepted P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction, using its original Foundation dependency. Existing prefix-width, carry/emission, actual representation and canonical-agreement theorems are reused. No new axiom, sorry, admit, native_decide, or by_contra occurs.

Root separately owns the zero-third-eleven scalar/history consumer, which can combine the SAME-history U-prefix(1,7,11) and upper bound U3≤1 with this lower bound. That source is not reproduced here. This packet does not claim compilation or resolution of P196. The withdrawn (1,7,10,9) fifth-column argument is not used.

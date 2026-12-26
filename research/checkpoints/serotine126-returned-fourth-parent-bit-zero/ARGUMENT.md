# Returned fourth parent: first bit zero

Status: source-only; native verification 和 independent source review are pending.

## Exact scope

The sole import is the accepted Foundation. All three public statements retain the SAME supplied canonical row `Canonical (orbit 196 k) d W`, with `4 ≤ k` 和 `5 ≤ W`.

The first two endpoints exclude the four prefixes 10,13,6,3; 10,13,6,12; 10,13,15,3; 10,13,15,12. The final endpoint assumes `[10,4+9*u,6+9*v,3+9*w]`, with `u ≤ 1`, `v ≤ 1`, `w ≤ 1`, then concludes `u = 0`. No ordering premise between w 和 v is supplied.

These are conditional original196 statements. This source does not produce the returned-fourth profile, claim a global cover, or attach an arbitrary numerical witness to the original orbit.

## Actual predecessor chains

| Current four columns | First predecessor | Second predecessor | Third predecessor |
| --- | --- | --- | --- |
| 10,13,6,3 | 5,6,13,1 | 2,13,6,0 | Its incoming edge is impossible |
| 10,13,6,12 | 5,6,13,5 | 2,13,6,2 | 1,6,13,0 |
| 10,13,15,3 | 5,6,17,11 | 2,13,8,5 | 1,6,14,2 |
| 10,13,15,12 | 5,6,17,15 | 2,13,8,7 | 1,6,14,3 |

Every edge uses one admissible row p with its actual low carry `carry p i` 和 reflected carry `carry p (L-i)`. NgCell retains both quotient equations plus the exact nongrowing emission identity. Its new bits are the actual `carry p (i+1)` 和 `carry p (L-(i+1))`; no independent bit witnesses replace these cuts.

Growth is excluded at the first edge because a growing output beginning 10 has second column at most 9. At the second edge, a growing output beginning 5,6 has third column at most 11, excluding 13 和 17. At the third edge, a growing output beginning 2 has second column at most 11. Hence all three incoming edges are nongrowing.

## Correlated terminal obstructions

For 2,13,6,0, the incoming predecessor has actual low carry at column 3 equal to 1 和 reflected carry there equal to 0. Foundation DecimalZeroGap.next_zero_no_overflow splits the zero fourth output into zero low/reflected outputs. DecimalZeroGap.simultaneous_zero_carries forces low carry at 4 equal to 0. DecimalDigits.column_equation at 3 then contradicts the incoming carry 1. This is the accepted SixZero ending mechanism, applied through Foundation equations after the new actual pullback.

For 1,6,13,0, a nongrowing image cannot begin 1. Growth forces previous outer column 10, then previous second column 5 with low carry 0 or 14 with low carry 1. The SAME reflected transition 和 third output 13 force previous third column 8 or 17. Its actual reflected inlet is at most 1, so the reflected contribution to the next output is at least 7. Fourth output at least 7 contradicts 0. Both new scalar proofs split the two binary reflected carries before normalizing quotient/remainder expressions.

For 1,6,14,2 or 1,6,14,3, the reused correlated obstruction forces fourth output at least 8. Its previous-third=9 case retains reflected inlet 0 from the SAME transition; an unconstrained 9+1 wrap is never permitted. Previous-third=18 contributes 8 or 9.

## Canonical transport

The reused actual_predecessor helper obtains the actual canonical row at k-1 from canonical_exists, orbit_positive, canonical_admissible, FoldedDecimal.representation_next 和 canonical decimal-length uniqueness. Width at least 5 implies previous width at least 4, sufficient for every used column.

Each public exclusion constructs four actual predecessors. After the first three nongrowth conclusions, nextWidth identifies their widths with W. The identities (k-1)-1=k-2 和 (k-2)-1=k-3 are proved explicitly. The final call derives k-3>0 from k≥4 rather than adding an ancestor premise.

The affine endpoint splits the bounded bits, then applies the appropriate exclusion to exactly the same k, W, d. No w≤v condition is used.

## Reuse 和 verification status

Thirty private declarations are copied verbatim from repaired a19a, whose genuine independent source peer is c178. Unrelated comments belonging to the following declaration are outside the compared declaration. The new module does not import a19a.

New material comprises ten nongrowing cells, two thirteen-output scalar cases, the growing 5,6 third bound, the 1,6,13 terminal obstruction, six actual-cut pullbacks, plus three public compositions. The original a19a source/audit/native preparation remains unchanged.

The Foundation is accepted. This publication executes no Lean process, official checker, custody validator, original endpoint, binary read, or branch/ref update. The 40 author checks cover structure, exact reuse, public/audit equality 和 preservation; they do not assert Lean acceptance.

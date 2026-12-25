# Complete phase0 to phase2 predecessor

Status: source only. This module 和 its pending phase2 prerequisite still require their own Lean gates. Frozen Completion34 is unchanged.

## Exact words 和 ports

The phase0 map is
`phase0Prefix L = zip(digits L 1 ++ [2 + exitCarry L 1],
(3 + exitCarry L.reverse 0) :: reverse(digits L.reverse 0))`.
The two source2 collars reset the reverse normalization inlet to zero. The selected physical pad is3 or4, 和 cancellation retains the complete target equation `phase0Prefix (Q 0) = Q 1 ++ [4]`.

The phase1 edge gives `Q 2 = aligned (Q 1) 1 0`, forward inlet-one exit0, 和 reverse inlet-zero exit1. Its full target terminal8 supplies the forward exit; its original prefix guard supplies the reverse exit.

## Correlated heads

The accepted opening theorem applies to the same nonempty Q0 和 gives its head8,17,or18. No fixed root-head8 premise is used.

For Q0=q::G, let c be the actual exit of G.reverse at inlet0. Its bound is c≤1. The phase0 head is
`(q+1)%10 + 3 + (q+c)/10`.
Thus q8/17 gives Q1.head12, while q18 gives Q1.head13.

For Q1=y::F, let d be the actual exit of F.reverse at inlet0. The phase1 aligned head is `(y+1)%10 + (y+d)%10`, hence5+d when y12 and7+d when y13. The reviewed phase2 predecessor already restricts Q2.head to6,15,8,or17. Since d≤1, only (y,x,d)=(12,6,1) or(13,8,1) remains.

The same prior phase2-to8 witness therefore gives exactly these necessary head chains:

| Q0 | Q1 | Q2 | Q3 | Q4 | Q5 | Q6 |
| --- | --- | --- | --- | --- | --- | --- |
| 8 or17 | 12 | 6 | 10 | 2 | 3 | 7 |
| 18 | 13 | 8 | 12 | 6 | 7 | 16 |

The output retains `phase0Residual G q = F ++ [4]`, `E = aligned F 1 0`, F.forward1 exit0, F.reverse0 exit1, 和 the actual Q0 forward/reverse formulas. Q2.reverse0 exit0 和 Q2.forward0=E.forward0 are explicit.

## Boundary cases

Empty Q0 has the full phase0 image[6], which cannot have terminal4. Empty Q1 contradicts the derived phase0 head12/13. Nonemptiness of the existing Q2 tail E forces F nonempty through the complete aligned image. The complete residual length then forces G nonempty; singleton Q0 和 Q1 cases are therefore excluded by the retained words, without extra width assumptions.

All50 prior conclusion fields are a literal prefix of the new physical conclusion after only adding the new existential witnesses. The original ReturningLeftCap family is selected once; no cap row, tail, or carry witness is independently replaced.

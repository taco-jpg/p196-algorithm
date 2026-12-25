# High F16 phase4/2 row restriction

## Result and scope

The complete same-word phase4/3/2 peel currently gives eight possible tuples
(N.head, C3.head, D3.head, exitCarry D3.tail.reverse 1).
The new source excludes exactly (5,4,2,0). Seven necessary tuples remain:

| N.head | C3.head | D3.head | actual reverse-tail carry |
|---:|---:|---:|---:|
| 5 | 13 | 6 | 1 |
| 6 | 5 | 2 | 1 |
| 6 | 14 | 7 | 0 |
| 7 | 6 | 3 | 0 |
| 7 | 15 | 7 | 1 |
| 8 | 7 | 3 | 1 |
| 8 | 16 | 8 | 0 |

These are necessary restrictions on existing physical witnesses. The source does not assert that every listed tuple is realizable. The remaining N.head=5 row survives. No whole F16 exclusion, full cap, or original196 bridge is claimed.

## Reusable full-word implication

For bounded E 和 D, e in {3,12}, the complete equation
phase2Residual E e = (2::D) ++ [16]
forces exitCarry D.reverse 1 = 1.

For E=[], the actual complete residual is [11] in both e cases; terminal16 rejects it. With E=a::T, put r=exitCarry T.reverse 0. The head equation is
(a+e/10)%10 + (e+(a+r)/10)%10 = 2.
The e=3 branch is impossible. The e=12 branch forces a=9 和 r=0.

The neutral9 forward inlet is exactly1. After cancelling only the first output2, the full remaining word is
W = zipWith (+) (digits T 1 ++ [8+exitCarry T 1])
                     (9 :: reverse (digits T.reverse 0))
  = D ++ [16].
It is not replaced by phase2Residual T 9, whose low inlet would be0.

Equal-length reversal 和 commutativity identify W.reverse with
ShiftedNinePrefix.word T.reverse (8+exitCarry T 1).
The already accepted source_zero_target_one theorem applies to the actual outlet exitCarry T.reverse 0=0. Boundedness comes from the complete target D++[16]. It gives exitCarry W.reverse 1=1. The leading16 of W.reverse transports inlet1 to inlet1, hence the stated carry on D.reverse. T=[] remains covered by this full-word proof; exitCarry [] 1=1 is never replaced by0.

## Same-word row reduction

Write C3=c::C4 和 D3=d::D4. Let r=exitCarry D4.reverse 1 和 s=exitCarry C4.reverse 1. These are actual tails, with r,s<=1. The existing whole-source reverse outlet0 gives (d+r)/10=0, so the aligned head is c=2*d+r. The phase4 residual gives
(c+1)%10 + (c+s)/10 = N.head.
The existing accepted digit_preimage_pair theorem gives c in {n-1,n+8} for n in {5,6,7,8}. Linear arithmetic gives the eight original tuples. If d=2, the full phase2 implication above forces r=1, removing only (5,4,2,0).

The consumer obtains the original physical producer once. Its original159 constructor entries are retained exactly. The extra160th conditional uses the same L,N supplied by the original high-arm result; the inner C2/D2/E2/C3/D3/E3 witnesses and all terminal10/16 residuals are retained in the extended predicates.

## Verification boundary

This packet contains source 和 text/hash/API-preservation validation only. No compiler, checker, numeric query, archive read, accepted-proof replay, or activation is performed. Independent review 和 native acceptance remain pending. The actual37 d755 arithmetic successor14cb is separately preserved with its original compiler diagnostics; this new module does not silently replace that dependency.

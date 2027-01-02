# Correlated three-block overlap retains a factor

This is a finite eight-clock contact derived from the negative-mask t=1
regulator and a palindromic outer rank contact. Its new feature is
**restoration of the factor by a seam correction** when the isolated short
outer block would lose it. It is not a repeatable width component or an
all-time result.

## Parameters and exact original rows

Take integers \(b\ge4,m\ge2\), and put
\[
r=b+1,\quad X=10^{b-1},\quad H=10^r=100X,\quad
u=2r,\quad v=(m+3)r+1,\quad
T=10^u=H^2,\quad U=10^v=10H^{m+3},
\quad L=mr.
\]
Let \(M_j=10^j-1\), \(R_j=M_j/9\). The literal palindrome
\[
P=M_b(1+U)+M_L T
\]
has three 9-runs of lengths \(b,L,b\) and the two zero gaps both of length
\(b+2\). Its genuine width is \((m+4)r\).
Set \(N_0=R_r P\). Define
\[
W(A,C)=A M_r(1+U)+C M_L T.
\]
The precise actual reverse-add steps are

| time | integer |
|---|---|
|0|\(R_rP\)|
|1|\(11X[M_r(1+U)+10M_L T]\)|
|2|\(W(11X+99,110X+99)\)|
|3|\(W(22X+88,220X+88)\)|
|4|\(W(44X+66,440X+66)\)|
|5|\(W(88X+22,880X+22)\)|
|6|\(W(176X-66,1760X-66)\)|
|7|\(W(836X+363,8360X+363)\)|
|8|\(W(1573X-275,15730X-275)+990X(1+U)-99(T/10+U/10)\)|

The last expression is exactly
\[
\boxed{
N_8=M_r\left[
(583X-275)+(15730X-275)H^2\frac{H^m-1}{H-1}
 +(15730X-2651)H^{m+3}
\right].
}
\]
Hence heavy inner and outer carries together retain the factor M_r.
No identity to a different known safe component or a subsequent clock is
claimed.

## Proof of the literal transitions

For any positive cap C with \(d=\operatorname{digits}(C-1)\le j\), define
\(\phi(C)=10^d-\operatorname{rev}_d(C-1)\). A standard exact block identity
is \(\operatorname{rev}(CM_j)=\phi(C)M_j\): the high block is C−1 and the
low j-digit block is the complement of C−1. The actual width is j+d.
It is valid also for a cap ending in zero, since ordinary decimal reversal
has the same integer value as reversal padded to the actual input width.

At time 0 the outer block is \(R_r M_b=R_b M_r\); by palindromicity of
R_b, its next value is 11X M_r. The inner R_r M_L likewise has next
value 110X M_L. Their actual input widths are 2r−1 and L+r,
respectively; the two blocks are separated by exactly one zero digit,
and reflection aligns their positions. This proves time 1.

At time 1 use common cap 11X, with \(\phi(11X)=99\), and middle block
start \(u+1\). The outer input widths are 2r, and the inner width is
L+r. The reflection of the inner block begins at u (since total width
is \(v+2r\)); both outer blocks reflect at their own paired offsets.
There is a one-digit gap below the middle block and no gap above it,
so this is exact original reversal. The sum gives time 2.

At time 2 the local cap precisions are r for A and r+1 for C. Thus the
outer physical widths are 2r, the middle width is L+r+1, and the
three blocks exactly fill successive intervals: u=2r and v=u+L+r+1.
Importantly the inner mask's one-digit axis offset is canceled by its
extra cap precision. Actual reversal swaps the outer blocks and fixes
the inner block position.

For \(k\in\{11,22,44,88\}\), the separated cap pair
\((A,C)=(kX+(110-k),10kX+(110-k))\) has
\[
\phi(A)=kX-k,\qquad \phi(C)=10kX-k.
\]
Indeed the two-digit decrement tail 109−k reverses to 100−k, and
the high repdigit k reverses to itself (the middle cap has an extra
zero appended to that high group). Multiplication by the actual block
width gives the displayed pair sums. Through time 5 all block precisions
stay fixed, so these are exact independent reflected-block transitions.

At time 6 both cap precisions have increased by one:
A=176X−66 and C=1760X−66. Every block has gained one leading digit 1,
and each units digit is 6 (each cap ends4). The fixed placements therefore
have a one-digit overlap at each seam, but the formal overlap 1+6=7
causes no carry. The true width is one larger, and reversal of the
digit sums at the overlaps is exactly the sum of each reflected
expanded block. Their positions are still paired because all widths have
increased together.

The short outer rank r now has a one-column cap overlap. More generally,
write a cap of width r+1 as \(B=aH+E\), where 1≤a≤9, E≥a+1, E<H.
Then
\[
BM_r=aH^2+(E-a-1)H+(H-E),
\]
a true three-block decomposition of width 2r+1. Its reversal yields
\[
f(BM_r)=(B+\phi(B))M_r
 +aH+10\left[\operatorname{rev}_r(E-a-1)-\operatorname{rev}_r(E-1)\right].
\tag{*}
\]
For A=176X−66, a=1 and E=76X−66. Subtracting a from E−1
does not borrow, so the bracket is −H/10 and (*) gives no correction.
Here the reversed decrements of A,C are respectively 340X−429 and
3400X−429 (reverse the tail X−67, whose padded digits are 9…933).
Their phi values are 660X+429 and 6600X+429. Since L=mr≥r+2, the
inner cap is disjoint. The exact time-7 row follows.

At time 7 the three expanded blocks still overlap by one digit, but
each leading digit is now 8 and each units digit is 7. The next-lowest
digit is 3 because both caps end63, so each sum 8+7=15 induces exactly
one carry and no further carry. Normalizing the overlapping digits
changes their formal values by −10 at the seam and +1 at the next
position. In the reversed word of total true width v+2r+1, the resulting
correction at the seam s is −99·10^(v+2r−1−s).
For seams s=u,v these exponents are v−1,u−1, respectively. Therefore
the correction to the sum of naively aligned local reversals is exactly
−99(T/10+U/10).

For the short outer cap B=836X+363, use (*) again: a=8,
E=36X+363. E−1 ends62, so subtraction of 8 borrows once
(replacing these two digits by54). Its reflected change is
\(2H/10-H/100\); (*) gives additional \(99H/10=990X\).
The reversals of the two cap decrements are 263X+638 and
2630X+638, hence cap sums 1573X−275 and 15730X−275.
Combining both outer corrections with the genuine seam correction
proves time 8 exactly.

Finally U=10H^(m+3), so the top residual absorbs its adjoining seam:
\[
[(1573X-275)M_r+990X]U-99U/10
 =(15730X-2651)M_r H^{m+3}.
\]
The bottom residual 990X has no own seam, but the other seam contribution
is −99H²/10, and their sum is −99H M_r/10. This gives the low coefficient
583X−275. The central M_L=H^m−1 is divisible by M_r, so dividing all
three terms gives the boxed quotient. This is numerical rank retention,
not a guarantee of an inductive family.

## Actual safety and width

Times 0 and 1 have genuine leading/units (1,9) and (1,0).
Times 2–5 have contiguous paired outer blocks; their cap and its phi
differ by 110 respectively (A=kX+110−k, phi=kX−k), so the high
and reflected low blocks are unequal. Every full row is nonpalindromic.
Times 6 and 7 have genuine leading/units (1,6) and (8,7). The next row
has leading 1 by the true growth from 8+7≥10, and units 5, hence is
nonpalindromic. Time 8 has no further claimed successor or rank reset.

The accompanying checker evaluates original unpadded BigInt reversal,
the full literal eight-clock identity and exact quotient; its finite
samples supplement rather than replace the analytic proof.

## Lean 4.19.0 verification

The exact source `CorrelatedRankRepair.lean` parameterizes b=k+4 and
m≥2, and uses the repository's original Lychrel196 reverse-and-add.
It proves the genuine simultaneous seam reversal correction, the local
short-block overlap identity, the last actual contact, the actual
width/safety of the last two rows, and the entire preceding original orbit.
In particular `orbit_table` states all eight literal successors and
`full_eight_safe_and_rank` states that every original row at times 0 through
8 is nonpalindromic, that time 8 equals the displayed quotient expression,
and that the original M_r factor divides it. No bounded-width enumeration
is used in these proofs. The exact source compiled in strict Lean 4.19.0
and passed independent official Lean kernel replay. All seven printed
endpoints use only standard axioms, and no `sorry`, `admit`, or
`native_decide`. Immutable Lean source:
`6efce41b7c170eef5d5c8c7a447e01c8dd5fb34b`.

This certifies precisely the finite correlated contact, not a connection to
a different-width component, future rank recurrence, or existence of a
Lychrel seed.

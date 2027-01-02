# One-digit append with leading replacement: exact scoped coalescence obstruction

This is an analytic reduction and a small exhaustive head-state checker, **not a
kernel-checked Lean proof, not a no-go for interior insertion or arbitrary
coalescence, and not a proof of Lychrel existence**.

Let F(n)=n+rev(n) with canonical decimal reversal. At every link let L be the
true decimal width of n (we may assume L>=2), a its leading digit and u its
units digit. Form m by replacing a by a' in 1..9 and appending d in 0..9:
m=10n+d+(a'-a)10^L. This operation has true width L+1. For h=d+a'-a,
the exact padded-reversal identity (also valid if d=0) gives
F(m)=10n+rev(n)+h(10^L+1).

There is no infinite all-safe chain of these links satisfying
F^3(n)=F(m). The single-clock coalescence F^2(n)=F(m) is impossible even
without this append format: S_t=F(n_t) would advance one actual clock per
link. If g_t is the true growth bit of F at n_t, the increment of width(S_t)
is 1+g_(t+1)-g_t<=1, so eventually all S clocks grow. After a growth its
leading digit is 1. A succeeding growth requires units 8 or 9, and at
most two further growths can occur before units 0; all-time growth is
impossible.

## Two-clock macro: head core

For F^3(n_t)=F(n_(t+1)), S_t=F(n_t) advances two genuine clocks. Modulo 9,
n_(t+1)=4n_t, and hence h_t=3n_t mod9. Its residue is one constant
c in {0,3,6} for all t.

Use a head state (a,u,H), where H in {0,1} is actual incoming carry into
the most significant addition column. Its exact outer image is
(a_S,u_S,g) with q=a+u,
a_S=1 if q+H>=10 else q+H, u_S=q mod10, g=[q+H>=10].
A necessary edge to (a',d,H') branches over the two actual high incoming
carry bits of the two S clocks and checks the resulting leading digit,
units digit, and number of growths 1+g'-g. It also checks
a'+d-a=h congruent c mod9. This is an overapproximation: no unexplained
choice is asserted to be a realizable interior. The companion checker
enumerates all 180 head states and both carry bits at both clocks and
removes dead ends and sources. The surviving cores are:
- c=0: (8,0,1), (9,0,0), (8,9,0/1), (9,9,0/1)
- c=3: (5,3,1), (6,3,0)
- c=6: (2,6,1), (3,6,0).

Every surviving edge preserves a,u. The tail-0/3/6 states have true
calendar F at n, then G,F at S; the tail-9 states have G at n, then F,G
at S. Therefore any infinite candidate eventually has fixed leading
digit and repeatedly appends the same digit d in {0,3,6,9}. Write n as
a fixed finite prefix followed by sufficiently many repetitions of d;
n'=10n+d. The following exact carry arguments exclude these cases.

## Tail zero

For sufficiently long zero tail, n=A10^t and F(n)=A10^t+rev(A) is a
literal palindrome (the reflected prefix is aligned at the opposite end,
with zeros between). Such a chain is not all-safe.

## Tails 3 or 6

Use the calendar n F -> S1 G -> S2 F -> S3=F(n'). Let x != d be the
deepest non-d digit, at folded depth r from the high end. All digits deeper
than r on both sides equal d, for large t. There must be such a digit
because the leading digit of the surviving state is not d.

Let gamma0=[d=6], c=2d-9gamma0 (6 or 3), gamma1=1-gamma0. On a uniform
2d stock all actual addition carry-outs equal gamma0, and uniform 2c
stock resets to gamma1. The low carry into n's pair r is lambda0.
If its low carry-out is gL, put delta=gL-gamma0. Then S1 raw pair at r+1
is 2c+delta, deeper raw pairs are 2c. (The high side already receives
the central matched gamma0.) G at S1 shifts the high side one position:
S2 raw pair r+2 is 2d+delta, deeper pairs are 2d. These stock values
are strictly away from the carry thresholds. S3 high digit r+2 must be
c+delta, whereas F(n') has c at that position. Thus delta=0.

Write Q for S1 raw pair r, kH,kL for the high/low carries out of this
pair in the S1 G addition. At S2 pair r+1, the high digit comes from
old r and low digit from old r+1. Their sum is
Q2=Q+d+kL-10kH. S3 at r+1 must have high and low digits c, just as F(n')
does (the prefix raw sums through r are unchanged by appending d).
Moreover its low carry-out must be gamma0, otherwise S3 low r+2 would
not equal c. Hence Q2=2d, and Q+kL-10kH=d.
If kH=0 then Q is small (<=d), so kL=0 and Q=d. If kH=1 then Q is
large (>=d+9), so kL=1 and Q=d+9.

For d=3, gL=gamma0=0 forces x+3+lambda0<=9. The high output at pair r
also has carry-out 0, so Q=2(x+3)+lambda0. Only Q=12 is possible, giving
x=3, lambda0=0. For d=6, gL=gamma0=1 implies x+6+lambda0>=10, hence
x>=3 and the high output at pair r also carries. Q=2x-7+lambda0.
Only Q=6 is possible, giving x=6, lambda0=1. Both contradict x!=d.
Every local argument occurs in complete ordinary pairs, far from the
true center, since the tail length may be taken arbitrarily large.

## Tail nine

The head-core calendar is n G -> S1 F -> S2 G -> S3=F(n').
Again let x!=9 be the deepest non-9 digit at depth r; if there is no such
digit n is itself a palindrome. For long tail, each pair in n contains
at least one 9. The low carry 1 is set at the outer head and all carries
then remain 1 through the entire n addition. S1 raw at r+1 is 9+x, deeper
pairs are 18. In S2 (the F step) its high digit at r+1 is x; write lambda1
for the low incoming carry there and gL1 for the low outgoing carry.
S2 raw r+2 is 17+gL1. S3 high r+3 from the G step must equal the target
9 there, so gL1=1. Now S2 raw r+1 is 2x+lambda1-1, and S3 high r+2
equals (2x+lambda1) mod10, which must be 9. With x!=9 this forces
x=4, lambda1=1. But then S2 raw r+1=8, and S3 low r+1 must be 9,
requiring incoming carry 1 and outgoing carry 0. S3 low r+2 from the
next raw 18 then equals 8, not the target 9. Contradiction.

The head core is deliberately a finite necessary overapproximation.
The analytic carry arguments use only genuine complete ordinary columns
inside sufficiently long eventually constant tails. No finite trajectory
survival or altered reverse-add semantics is asserted.

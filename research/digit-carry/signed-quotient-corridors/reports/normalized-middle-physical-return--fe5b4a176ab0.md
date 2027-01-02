# Exact autonomous middle renormalization and genuine eight-clock return

2027-01-01. Independent continuation of signed-three-lump-renewal-20270101.md (9a2f30eae088f63ffe8607ec4439755fd66ace25), after reading global-binary-carry-nonclosure-20270101.md at d0c384a524a19522b45249c5908c39fd1d463bca and the subsequent global corridor obstruction. No all-time witness or Lean kernel acceptance. The original operation is unchanged.

## Exact autonomous renormalization

Write F_p(z)=(z-1)+R_p(z-1)-(10^p-1), with 1<=z<=10^p and R_p padded decimal reversal. In the opposite-sign three-lump region the middle update is B'=sign(B) F_p(|B|). Suppose F is nonzero. Its coefficient word has symmetric signed digits in [-9,9]. If l=v10(F), stripping its l zero exterior coefficient pairs leaves an effective word of length p-2l, hence |F|/10^l <10^(p-2l). In particular every nonzero output, with actual width increment g=0 or 1, has balanced precision: if v=v10(B'), w=|B'|/10^v, then 1<=w<10^(p+g-2v).

For an input already in this balanced form let m=p-2v, w=|B|/10^v. The padded digits of |B|-1 are v leading zeros, the m-digit word w-1, and v trailing nines. Consequently
    F_p(10^v w) = 10^v F_m(w).
Let u=|F_m(w)|/10^l with l=v10(F_m(w)). The exact normalized update (whenever nonzero) is
    (m,w,s) -> (m+g-2l,u,s sign(F_m(w))), v -> v+l.
Thus the valuation never decreases after the first nonzero middle output; its increases are exactly tied to reductions in effective precision. This is an autonomous reduction conditional on the genuine opposite-sign region, not an assertion that arbitrary g is physically feasible. In a positive-growth macro the normalized sign must return as well as w and m. With sum l=h>0 the calendar then has exactly 2h growth clocks.

A bounded abstract graph of all positive w<10^m divisible by 11 and not by 10, m<=5, both signs, either growth bit, retaining only nonzero successors in scope, contains 18164 incident vertices, 21582 edges, one cyclic SCC of 650 vertices. The shortest positive-gain sign-preserving closed walk in this graph has 8 edges. This is a statement about the bounded abstract graph only.

The eight-clock exact cycle, starting in effective precision 3, is:
(m,w,s)=(3,495,+),(4,11,-),(4,9889,+),(4,8778,+),(5,6556,+),(5,37884,-),(5,23243,+),(5,52525,-),(3,495,+).
Growth bits 10010000; valuation gains 00000001. Direct substitution proves each edge; the last edge has F_5(52525)=-4950. The nine-clock cycle (2,11,+),(3,88,-),(3,132,+),(4,737,-),(4,2893,+),(4,4125,-),(4,1661,+),(4,7678,-),(4,5445,-),(2,11,+) has growth 101000000 and valuation gains 000000001. Unlike the previous negative search, exact autonomous middle return is possible.

## Factorized exterior lifting

Put d=10^p, e=[C<0], f=1-e=[B<0], X=A-f, Y=C mod d. The previous exact triple formula reduces to
    C1 = Y+R_p(X)-d
    e1 = [C1<0]
    X1 = X+R_p(Y)+e1
    g = [X1>=d]
    d1 = 10^g d
    Y1 = C1+e1*d1.
This follows immediately by substituting A=X+1-e,C=Y-ed into A'=A+R_p(Y)+e and C'=C+R_p(X)-d(1-e), then requiring opposite sign at the next clock. No guessed center: X1 determines actual leading width. To lift a middle path, impose e1=[B1>0] at each step and its specified g. A return requires A_T=100^h A_0 and C_T=C_0, not just the sign and growth bits.

## Actual divisible-11 finite middle return, uniform in two parameters

Here is an actual ten-clock trace. The tuple columns are p,A,B,C. It realizes the eight-clock cycle above, then the first two clocks of its next lap.

```
0   5    61623      4950     -29525
1   6    119031     -110       3091
2   6    309331     98890   -965998
3   6    509762     87780   -832095
4   7    1019524    65560   -564190
5   7    1204874  -378840   3694911
6   7    2399837   232430  -2521068
7   7    4798585  -525250   4868864
8   7    9487269    49500   -272162
9   8   17874549    -1100   9355687
10  8   96529939   988900  -6096442
```

For every integer j>=0 and r>8+2j, let lambda=10^j and x=10^r. Define
    N(j,r)=61623 lambda^2 x^2 +4950 lambda x -29525.
Its actual reverse-and-add orbit has the displayed triples with (p,A,B,C) replaced by (p+2j,lambda^2 A,lambda B,C). This is exact for the entire finite integer, not a boundary limit.

Proof of scaling: for C>=0, reversal of C padded by 2j extra leading zeros multiplies its reversal by lambda^2. For C<0 use d_j+C=d_j-1-(|C|-1), reverse the complement, then add e=1. In both cases U_j=lambda^2 U. For W, if f=0, the extra trailing zeros of lambda^2 A reverse to leading zeros; if f=1, lambda^2 A-1=lambda^2(A-1)+(lambda^2-1) has 2j trailing nines, which reverse to leading nines and cancel the additional -d_j term. Thus W_j=W. For the middle use the exact balanced identity F_{p+2j}(lambda |B|)=lambda F_p(|B|) by leading zeros and trailing nines, so B'_j=lambda B'. Admissibility of X_j=lambda^2 A-f and the exact width inequalities follow by scaling the corresponding integer bounds (when f=1, X_j=lambda^2 X+lambda^2-1). In each of the 11 rows B differs from the corresponding reverse middle coefficient V (direct substitution). All signed coefficient differences are of absolute value <2*10^(p+2j)<x. Equality of N and its reversal would therefore force the constant difference zero modulo x, then the middle difference zero modulo x, a contradiction. So all 11 states are nonpalindromic. Divisibility by 11 follows because B is divisible by 11 and A+C is divisible by 11 in every row, and lambda^2=1 mod 11. This gives genuine finite seeds of arbitrary widths satisfying the stated finite middle return and safety, but NOT an all-time Lychrel family.

At t=8 the middle coefficient is exactly ten times its starting value and physical width grew by two, with actual integer reversal at each clock. The head and tail do NOT return: 9487269 != 100*61623, -272162 != -29525. Thus this construction is a new physical partial return, not a closed macro. It also follows that strict impossibility of a middle return (without cap closure) is false. At clock 11 this particular calendar fails (both actual width and sign), so it must not be iterated inductively.

## Evidence and search scope

The independent literal BigInt audit normalized-middle-renewal-audit-20270101.js checked j=0..100, two valid gap widths each: 2020 original transitions, 2222 nonpalindrome states, 2222 divisibility checks, all passed. The symbolic argument above, not the finite sample, proves the uniform finite trace.

Exact exterior enumeration for the nine-clock cycle at p=2 and p=4, and eight-clock cycle at p=3, covered 181808010 admitted roots across both signs. No complete physical lap at those precisions. Larger-precision sampled paths did realize complete eight-clock laps. A separate 80 million fixed-seed root trial search at p=5 and p=7, both signs, pursued repeated eight-clock calendars. Maximum physical prefix length was 10, with zero second complete laps. This is a finite search only; no all-width exclusion claimed. See the repeated-calendar C++ source and output.

Remaining obligation is an exact cap closure compatible with a normalized middle cycle (potentially different effective widths/calendars) or a genuinely changing macro that avoids returning cap coefficients. The old pointwise T>=0 corridor was abandoned because of the preceding global obstruction. No local staggered-wall search repeated. Lean unavailable in this runtime; companion finite-cycle Lean draft is uncompiled.

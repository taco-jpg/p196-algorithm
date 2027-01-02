# Scoped adjacent-rank and Pal7 obstructions

These three static negative results are independent, confined to the stated source rows/branches. None proves a general component or Lychrel obstruction.

## Excluding exact adjacent old-minus-factor predecessors of the N75 cap Q

Scope: r>=6, R=10^r, X=10^(r-2), Q=(13X+8)(R-1). This Q is a known genuine positive safe predecessor in the N75 component (its true F next is (43X-23)(R-1), also same next as N75 after one further F). Claim: there is no positive integer n divisible by H-1, H=10^(r-1), with exact original f(n)=Q. This does NOT exclude an n with f(n) merely samefolded as Q, nor other ranks.

Set w=r-1>=5 and M=H-1. Algebra Q=13H²+(787/10)H-8 gives 10Q ≡837 mod M. Its true width is 2w+2, so any source n has width 2w+1 or 2w+2 (decimal reverse-add gains at most one digit). Write n=(H-1)(aH+B), 0<=B<H. Then a>=1; a<=100 follows from the width bound. Denote by R_j the j-digit padded reversal.

## Ordinary one/two-digit overlap

If B>=1 and E=B-1>=a, true blocks of n are a | E-a | H-1-E, with lower two blocks padded w digits. Let h=digits(a)∈{1,2}, K=10^h, E=K P+e, c=[e<a], u=e-a+Kc, 0<=e,u<K. The reversal is exactly
R(n)=(H-1-R_w(E))HK + K R_w(E-a)+R_h(a)
where R_w(E)=R_h(e) H/K+R_(w-h)(P), and R_w(E-a)=R_h(u) H/K+R_(w-h)(P-c).
Put Δ=P-R_(w-h)(P), δ=R_(w-h)(P-c)-R_(w-h)(P). Then
f(n)=(a+K-R_h(e))H²+(KΔ+e-a-K+1+R_h(u))H-KΔ+Kδ+R_h(a)-1-e.
Reducing mod M yields f(n)≡J+Kδ, where J=R_h(u)+R_h(a)-R_h(e).

If c=0 then δ=0. Since |J|<=198, the congruence 10J≡837 (mod M) is impossible by M>=99999 and last decimal digit.

If c=1 then P>=1, and subtracting one from its padded w-h-digit decimal word gives δ=H/K-11·10^k, 0<=k<=w-h-1. For h1, J=10. For h2, let d be the carry out of the units addition u+a=e+100; then J=10+99d (units contribution after digit reversal100d, tens10-d). Thus 10f(n)≡10J+10-110K·10^k. For h1 this requires 1100·10^k≡-727 (mod M); for h2 it requires 11000·10^k≡-727 or 263. None hold. Indeed if k<=w-h-3 the positive sparse value lies between 110K and H*0.11, strictly above263 and far below M-727; the two remaining k=w-h-2,w-h-1 give residues H/10+1 and 11, respectively.

## Low-block underflow and zero B

If 1<=B<=a, the normalized source is (a-1) | H-1-(a-B) | H-1-(B-1), both lower blocks padded w. Here true leading cap a-1 is positive and h=digits(a-1)∈{1,2}, K=10^h (a=100 is allowed here). Consequently f(n) mod M equals
R_h(a-1)-K(R_w(a-B)+R_w(B-1)).
Both reversed inputs are <=99 before reversal, so R_w(v)=R_2(v) H/100. Multiply residue by10 and reduce mod M: for h1, 10R_1(a-1)-R_2(a-B)-R_2(B-1), magnitude <=198; for h2, 10[R_2(a-1)-R_2(a-B)-R_2(B-1)], magnitude <=1980 and multiple10. Neither can equal837 modulo M.

If B=0, actual n=a(H-1)H, reversal drops the trailing H zeros. Normalize a(H-1)=(a-1)H+H-a; the leading coefficient a-1 is positive for eligible width, and now f(n)≡R_h(a-1)-K R_w(a-1). Same bounds apply. All real width/underflow branches are exhausted for this exact target and rank. No assumption about palindromicity of source required.

This is an analytic obstruction, not an enumerated cap search or any general factor-release theorem. In particular it leaves the desired S1(r,gap2) ↔ N75_r common-future relation unresolved.

## Exact adjacent ± factor aliases excluded at three known even folded states

Let r>=5, w=r-1, R=10^r and H=10^w. Consider the following physical raw rows of even decimal width 2r, with r ordinary outer-to-inner pairs:
- Q: [3,12] 9^(r-4) [6,15]
- N75: [7,4] 9^(r-4) [14,11]
- S1: [1,0] 9^(r-4) [18,17]
These are the known N75-component predecessor, N75 canonical starting role, and S1(r,gap2) canonical starting role. The claim is that NO samefold positive representative of any of these three rows has any factor 10^(r±1)±1.

Write its low/high pair digits x_i,y_i with x_i+y_i=q_i, i=0..w (note r=w+1), and y_0>0. Split into three base-H blocks A,B,C (top, middle, bottom); A=10y0+y1, C low w digits, B middle w digits. Its first two digit columns are B0=x_w, B1=y_w, C0=x0,C1=x1; later B_i=y_(w+1-i), C_i=x_i for 2<=i<=w-1. This explicit split handles true width and arbitrary independent digit choices.

## Lower adjacent minus H-1

Modulo H-1 the numeral is A+B+C, bounded strictly between 0 and 3(H-1). The two possibilities are M=H-1 and 2M. In the decimal addition of these three blocks, the first two uncarried column totals have sum S=q0+q1+q_w. If output is M, the units/tens digits are 9,9 and necessary S-18=9c1+10c2; if 2M they are 8,9 and S-17=9c1+10c2, with nonnegative carry bits c1<=2,c2<=2. For Q, S=30, yielding12 or13, impossible. For N75, S=22, yielding4 or5, impossible.

For S1, S=18. Only M is viable (2M would force1=9c1+10c2). M forces c1=c2=0, and actual top A=10. Units output9 forces x_w=9,y_w=8. Thereafter each uncarried B_i+C_i<=18. No positive carry can be born when output digit is9 and incoming carry0, as 9+10=19>18. Hence all remaining sums must be9. At i=2, B2=y_(w-1)=9 (q_(w-1)=18), so x2=0, y2=9. At i=w-1, C_(w-1)=9 from that same q18, B_(w-1)=y2=9; sum18 contradicts9. Therefore no lower minus alias.

## Lower adjacent plus H+1

Modulo H+1 the numeral is A-B+C. Its range lies strictly between -(H+1) and 2(H+1), so it is either 0 or H+1 if divisible. Case0 means C+A=B; the first two column relations enforce q0+q1-q_w=9c1+10c2. This is -16 for S1, impossible, and zero for Q,N75 so c1=c2=0. Further digits of A vanish, so no carry can be born; x_i=y_(w+1-i) for every i=2..w-1. Reflecting the same equation yields q_i=q_(w+1-i), contradicted by q2=9 versus q_(w-1)=6 (Q) or14 (N75).
Case H+1 means C+(A-1)=B+H; replacing A by A-1 changes the first-two digit total by -1 if y1>0 and +8 if y1=0. The corresponding q0+q1-q_w correction is then -1 or8 for Q,N75 and -8 for S1 (its y1=0). None equal 9c1+10c2. Thus no lower plus alias.

## Upper adjacent rank 10^(r+1)

For a positive representative N of width2r, put P=10^(r+1). If N=(P+1)U or N=(P-1)U then 1<=U<10^(r-1) (or at endpoint U=10^(r-1) for minus, since (P-1)*10^(r-1)=10^(2r)-10^(r-1) still has width2r). In the plus case disjoint blocks U and U padded to r+1 have at least two central0 digits. For minus, blocks U-1 and P-U give at least two central9 digits (including the endpoint U=10^(r-1), for which U-1 still has r-1 digits). Thus last ordinary raw must respectively0 or18, whereas these three candidate states end15/11/17. Neither sign works.

This is a static exact samefold obstruction at the specified three rows and specified adjacent ranks, not a claim about later contact or arbitrary factors. It does not preclude unbounded safe components.

## Odd r, even lag s Pal7 matched11 branch

For a literal trailing-power palindrome 10^s P, P pal, that is an F predecessor of S14(r,0) with r odd, s even, 5∤s, and final matched11 inverse column q11: first source q0=7, q1=4, then inverse output9 allows q=4,9,14 along cut cycle 00→01→11→10→00, with q9 self-loops at opposite cuts. After q1 the state is Opp01; reaching matched11 before final q11 requires 1 mod4 further switch cells. For full reciprocal raw Q(z)=(1+z^s)P(z), the derivative mod5 is exactly 2(1+z)(1+z^(r−1))(1−z^r). A primitive 2s-th root in characteristic5 forces r−1≡s mod2s (r odd rules out the second factor 1−z^r). In characteristic2 reduce Q modulo 1+z^s: the all-nine baseline R_(2r) leaves 1+z, canceled by fixed q1=4 and its reflection (positions 1 and 2r−2). Terminal q11 odd; remaining interior switch markers each contribute z^i+z^(2r−1−i). Reflection of residues i↔1−i has no fixed point for even s; cancellation requires an even number of these orbit-pairs, contradiction. This excludes only the matched11 final-q11 branch for these r,s; no statement for matched00, odd s, or multiples of5. No extra selector scan.
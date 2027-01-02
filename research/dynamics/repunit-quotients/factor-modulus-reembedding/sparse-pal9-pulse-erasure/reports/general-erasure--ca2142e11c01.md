
# GGFF erasure of arbitrarily spaced pal binary payload, and a Pal9 component edge

Joint with the sparse Pal9 stride observation; finite exact unequal-age coalescence, no unbounded component certificate yet.

Let k≥5, X=10^k, R_k=(X−1)/9, Q=10^(2k−1), P=10Q=X², Y=10Q², R=QY=10^(6k−2). For any 1≤x≤8 take a=xR_k, b=(9−x)R_k+X/10. Use the exact signed channel

  N(a,b,v)=(aQ+v/10)Y²−(bQ+a)Y+b−vQ
           =(R−1)(aY−b+vQ).

Let W be a nonzero palindromic binary tape padded to k digits, with consecutive ones spaced at least four positions (leading/trailing zero padding is allowed). Source v=−5W. At the same geometry compare the pulse-free source v=0.

## Actual four-clock literal erasure

Both sources have the same cap trajectory:
  (a,b)
  (X,−1)
  (11X,0)
  (11X,−99)
  (22X,−88).

The nonzero payload takes exactly the values
  −5W → 45W → −495W → 5445W → 0,
while the pulse-free source keeps v=0 throughout. Thus literal f^4(N(a,b,−5W))=f^4(N(a,b,0))=N(22X,−88,0).

Derivation: the signed channel table in the asymmetric cap packet applies at every source of these four clocks. Internal guard P>max(10a,10|b|,|v|)+1 holds uniformly; a≤22X, |b|≤X, |v|≤5445 W<545X, and X≥10^5. The actual scaled outer signed low and middle coefficients lie in (−Y,Y) because Y=X^4/10 dominates 545X³ and 22X³. Top cap is nonzero and its actual auxiliary width d=k,k+1,k+2,k+2 respectively, for BOTH payloads. The old ample uniqueness guard is not invoked: the true normalized three blocks and their exact reversal suffice.

At the first clock R_k(b)=(9−x)R_k+1, Phi_k(a)=X+X/10−a. At the second, b=−1 gives Phi_(k+1)(1)=10X, and R_(k+1)(X)=1, so b becomes0. At the third, Phi_(k+2)(11X)=99. At the fourth, Phi_(k+2)(99)=11X and R_(k+2)(11X)=11. These give the exact cap states. The signs of e0 (low borrow) match between the nonzero and zero payloads at each clock, including b=0 and v=0 cases.

The literal isolated pal blocks imply
 R_k(5W)=5W,
 R_(k+1)(45W)=54W,
 R_(k+2)(495W)=594W,
 R_(k+2)(5445W)=5445W/10.
These include explicit padding: 5445W has natural padded width k+3, one longer than d at that clock, so reversal restricted to that width is the exact terminating value with denominator10. The product coefficient length at most4 and the gap condition guarantee no overlapping pulses. Substituting into the signed table proves the v trajectory. These are exact integer numerals even when a coefficient is a terminating rational.

The real widths of both histories are 11k−3,11k−2,11k−1,11k−1,11k−1 (calendar GGFF). All states are nonpalindromic. At the first three clocks the top parameter geometry gives nonzero leading difference from double: respectively proportional to X−2a,9X,−11X times QY²; the other signed coefficient contributions are strictly smaller. At clock4 the a difference cancels but v difference −10890W and middle difference −110Q have the same negative sign (v0 case retains the middle term); the bounded constant term cannot cancel. The final common state is (R−1)(22X Y+88): its first two decimal digits are22, its last two are12 by the complement normalization, so it is nonpalindromic. This is not samefold equality initially for nonzero W; convergence uses four actual clocks.

## Explicit literal Pal9 role (independent stride selector)

Put H=6k−2, M=5k−1, q=2k−1, m=4k−1. The quotient u=aY−b+vQ is strictly below R. Let A=u−1. In decimal digit polynomial notation (z encodes place), the actual A has width M and

  A(z)=9R_m(z)−b(z)−5 z^q W(z)+z^m(a(z)−1),

where R_m(z)=1+...+z^(m−1). The subtractions are digitwise no-borrow, since b and 5W occupy disjoint positions in an all-9 lower field. The full digit polynomial of N=(R−1)u is (z^H−1)A(z)+9R_H(z); its full raw reflected sum polynomial equals

  Qraw=(z^H−1)(A−rev_M(A))+9(1+z^M)R_H(z).

For the pulse-free source A is a palindrome (a−1 contrasts the complementary b), so the second term is the pure S9 baseline. For v=−5W, the new reflected difference is 5(z−1)z^q W(z).

Take the concrete infinite parameter subfamily k≡2 mod9, k≥11, s=M/9=(5k−1)/9, i=(k−1−s)/2; s, i are integers, s≥4 and i≥0. Let W(z)=z^i(1+z^s), binary pal padded k, gap s. Then

  Qraw/(1+z^s)=9R_H(z) Σ_(j=0)^8 (−1)^j z^(js)
               + 5(z^H−1)(z−1) z^p, p=q+i=4s−1.

The baseline polynomial has only 0 or9 coefficients: before M=9s they are alternating s-blocks of9 and0, then plateau9 because H>M, and the high half follows by reciprocity. At p=4s−1 baseline0 receives +5; at p+1=4s baseline9 receives −5, and the reflected pair of changes has the same valid digits. Thus the displayed quotient is an actual decimal palindrome Ppal beginning and ending9. The literal positive Pal9 source 10^s Ppal has true width H+M and the full raw polynomial Qraw, hence exactly the same original first numerical future as the sparse payload source. It is nonpalindromic because its units are zero. It reaches the pure S9 component through the genuine four-clock erasure (same first future and same remaining three real clocks).

This gives an exact structured Pal9 role at trailing-zero rank s connected to pure S9 at literal factor rank H. These 'ranks' refer to different operations; no new divisor gain by itself is claimed. Still no repeated k- or H-shift in an undirected safe component has been proved. The arithmetic selector and erasure work were developed independently in parallel and then coordinated, not counted as two disjoint breakthroughs.

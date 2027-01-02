
# Asymmetric signed cap channels with mixed-quadrant clocks

This is an exact finite family of original decimal reverse-and-add histories, not a regenerated rank or Lychrel proof. It extends the equal-cap scalable-contact calculation by allowing independent signed mid/terminal coefficient b.

## Definitions and physical guards

Let S,T,P,Y be integral powers of ten, Q=P/T. Put A=Sa>0, B=Sb and V=Sv integers, where a,b,v may be terminating decimal rationals. The actual positive integer is

  n=(aQ+v/T)Y^2 −(bQ+a)Y + b−vQ,

and its integer scaled numeral W=ST n has signed radix-Y coefficients AP+V, −BP−TA, TB−VP. Assume n is integral, P>max(TA,T|B|,|V|)+1, and Y>100 ST P^4. The last bound is deliberately ample for true separation and coefficient uniqueness, not necessary. Write P=10^r,Y=10^m. In this range Q≥10. For x≥0 define R_d(x)=rev(x)·10^(d−digits(x)), with R_d(0)=0, using ordinary reversal; this allows terminating fractional values when x is longer than d. For x>0 write Phi_d(x)=10^d−R_d(x−1)>0.

Let e0=[V>0 or (V=0 and B<0)], e1=[B≥0], z=[V<e1], h=A−z. Set d=digits(h) if h>0, and d=0 if h=0. In the latter case require (V−e1 mod P)≥P/10, so the normalized top block really has r digits. This gives true decimal width of W equal to 2m+r+d, and true width of n lower by log10(ST). No leading virtual digit is counted.

## Exact original step

The actual next n'=n+rev(n) has the same polynomial form with a',b',v':

  a'=a+( B≥0 ? R_d(B) : Phi_d(−B) )
  b'=b+( e0=1 ? R_d(A) : −Phi_d(A) )
  v'=v+T*C

where
  C=Phi_d(V)    if B≥0,V>0;
  C=R_d(−V)     if B≥0,V≤0;
  C=−R_d(V)     if B<0,V≥0;
  C=−Phi_d(−V) if B<0,V<0.

There is no division-rounding operation here. All reversals are exact decimal padded reversals, possibly interpreted in Z[1/10] after clearing denominators.

Proof: normalizing the three signed radix-Y coefficients of W, its low, middle and high digit blocks are respectively

  TB−VP+e0 Y,
  −BP−TA−e0+e1 Y,
  AP+V−e1.

The guard gives exactly the specified borrows: e0 is the sign indicator of TB−VP; e1 is the sign indicator of −BP−TA−e0. The two low r-digit residues below the top are TB mod P and P−TA−e0; their signed high P-coefficients are −V−[B<0] and −B−1. The actual top residue is V−e1 mod P, with high coefficient h. The two lower blocks have true padded width m, the top width r+d.

For a signed high coefficient j within an (m−r)-digit block, its reversal contribution after multiplication by P·10^d is represented by K_e(j): R_d(j) if e=0, and 10^d−R_d(−j−1) if e=1, together with subtraction of e·P·10^d from the lower coefficient. This is just the identity R_w(10^w−x)=10^w−1−R_w(x−1), for 0<x≤10^w.

Reverse the three normalized blocks, keeping their true lengths, to obtain the three coefficients of rev(W):

  Y^2: 10^d R_r(TB mod P)+K_e0(−V−[B<0]),
  Y:   10^d R_r(P−TA−e0)+K_e1(−B−1)−e0 P·10^d,
  1:   10^d R_r(V−e1 mod P)+R_d(h)−e1 P·10^d.

Since ST is a power of ten and W=ST n, ordinary rev(W)=rev(n), not rev(n) times a scale. Substituting the positive and negative branches of the same complement identity into these three terms yields exactly

  A_rev=Q(a'−a)+(v'−v)/T,
  B_rev=−Q(b'−b)−(a'−a),
  C_rev=(b'−b)−Q(v'−v).

For example if B<0, 10^d R_r(TB mod P)=Q Phi_d(−B)−10^d; this is why v' decreases instead of increasing in that half-plane. For e0=0 the middle residue contributes Q Phi_d(A)−10^d, while e0=1 gives −Q R_d(A)−10^d after subtracting e0 P·10^d. The constant term similarly splits at V=e1. These identities include B=0,V=0. Adding the literal numeral n gives the displayed map. Its future applicability requires the new physical guards, not merely formulas.

## Exact safety while guards hold

If n=rev(n), the actual n'=2n. Coefficient uniqueness in this separated radix implies a'=2a,b'=2b,v'=2v: the linear parameter-to-coefficient determinant (using positive magnitude bQ+a for the middle) is 1/T−Q^3, nonzero. Clearing the additional power of ten K from padded reversals requires K≤P; each of the three cleared coefficient differences has magnitude below 10 ST P^3<Y/2. Reducing modulo Y proves uniqueness.

In the mixed quadrants B≥0,V≤0 or B<0,V≥0, b'−b has strictly opposite sign to b (when b=0 it is strictly negative). Thus b'=2b is impossible. For B=0,V>0 it is strictly positive and also excludes equality.

In the same-sign strict quadrants, padded reversal preserves residues modulo 9 in Z[1/10]. Hence v'≡2 mod9 if B≥0,V>0; v'≡−2 mod9 if B<0,V<0. The other quadrants give v'≡0. Therefore an initial v not congruent to either +1 or −1 modulo 9 guarantees every later separated source is nonpalindromic, regardless of quadrant sequence. This is a finite guard-conditional statement.

## Arbitrarily precise two-flip actual pulse

For L=(100^k−1)/99, k≥1, T=10, start (a,b,v)=(42L,76L,−51L). Exact two actual clocks yield

  (109L,−(89L+11)/10,99L)
  (110L+99,(8822L+88)/10,−9801L).

The guard holds for independently chosen P,Y sufficiently large (for example P=10^(2k+12), Y=10^(8k+55)). At the first clock R_{2k}(76L)=67L, Phi_{2k}(42L)=(849L+11)/10, R_{2k}(51L)=15L. At the second true cap width 2k+1, R_{2k+1}((89L+11)/10−1)=989L−89, R_{2k+1}(109L)=(8911L+99)/10, and R_{2k+1}(99L)=990L. Substituting proves these rows, including all sign changes and the mixed-quadrant safety of the original states.

## Four-flip precision growth (actual FGGG)

Let X=10^k, R=(X−1)/9, k≥3, x any digit 1≤x≤8, T=10. Start a=xR,b=(9−x)R,v=−5R. The following exact sequence of actual reverse-add steps holds:

  (xR,(9−x)R,−5R)
  (9R,−X/10−1,45R)
  (2X−2,9X/10−2,−(X−1))
  (11X−22,−11X/10−11,99(X−1))
  (110X−132,869X/10−110,−11(X−1)).

All entries are integers in this family. First cap width d=k, then k,k+1,k+2,k+3. Thus actual original decimal growth calendar is F,G,G,G, with three genuine digit gains. The sign pairs are +−,−+,+−,−+,+−. All rows nonpalindromic by the mixed quadrant rule. P=10^(k+10), Y=10^(4k+50) are sufficient, and any larger independently chosen powers meeting the same guards work.

For the first clock, R_k of each repdigit is itself, Phi_k(xR)=X+X/10−xR, giving a1=9R, b1=−X/10−1, v1=45R. For the second, Phi_k(X/10+1)=X−1, R_k(9R)=9R, R_k(45R)=(6X−6)/10, so a2=2X−2, b2=9X/10−2, v2=−(X−1). For the third clock, 9X/10−2 is the palindrome with endpoints 8 and interior 9, and R_{k+1}(9X/10−2)=9X−20. Also Phi_{k+1}(2X−2)=2X+9, and R_{k+1}(X−1)=10(X−1). Hence a3=11X−22,b3=−11X/10−11,v3=99(X−1). At the fourth clock, writing B3=11X/10+11, the signed cap reversals are R_{k+2}(B3−1)=X+110, R_{k+2}(11X−22)=88X−99 and R_{k+2}(99(X−1))=11(X−1). These give a4,b4,v4 as claimed.

## Exact coordinate exchange, not recurrence

The polynomial itself obeys the identity

  (a,b,v,Q,T,Y) → (a/J,b,Jv,Q/J,TJ^3,JY)

for an integral power of ten J dividing Q; P changes to J^2 P. Indeed leading and middle coefficients are divided by J^2 and J respectively, while the constant coefficient is unchanged. This can increase the chosen outer rank/precision without changing the actual numeral. However Q decreases, and guard P>TA,T|B| imposes a bound on a,b relative to Q. Hence this identity alone cannot iterate indefinitely. Actual contact and replenished Q/another independent resource are necessary.

The exact four-sign map reduces at v=0 to n=(QY−1)(aY−b). This factor remains while the separated v=0 branch is valid. A negative v=-T c with B≥0 and R_(d−log10 T)(c)=c can enter that line at a single true safe step; the identity is not an automatic new divisibility rank or regenerative return.

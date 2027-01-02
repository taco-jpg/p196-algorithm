
# Actual internal and outer contact of the four-flip signed pulse

Companion to README.md, not a general rank-gain or all-time theorem. Use X=10^k, T=10, Q=100X, P=1000X and

  N(a,b,v)=(aQ+v/10)Y²−(bQ+a)Y+b−vQ.

The initial and first four triples are the exact four-flip family from the README for 1≤x≤8, R0=(X−1)/9. Here the much smaller P still makes the original internal guard hold at times 0..3. If Y is sufficiently separated, these steps have growth FGGG and time4 is

  a=110X−132, b=869X/10−110, v=−11(X−1).

## 1. Single internal contact: exact repair, k≥3

Now Q<a<2Q, 0<b<Q and 0<−v<P. In normalizing W=10 N, the low block is 10b−vP>0, middle block is Y−bP−10a, top AP+V−1. The middle r-digit residue changes from P−10a to 2P−10a, with high signed coefficient −b−2. The true top cap width d=k+3.

Using the original block reversal identity, the output Y² coefficient is still the usual one with a'=a+R_d(b), v'=v+10R_d(−v). Relative to the putative update of b using Phi_d(a−Q), the middle coefficient incurs an extra −[R_d(b+1)−R_d(b)]Y and the constant an extra Phi_d(a−Q)−Phi_d(a). Here b ends in zero, and the padded leading 3-digit cap of a−1 changes from 109 to 009 under subtraction of Q. Therefore

  R_d(b+1)−R_d(b)=Q,
  Phi_d(a−Q)−Phi_d(a)=1.

The extra −QY+1 is exactly absorbed by increasing b by one, so the genuine original result agrees with the old signed map despite its failed internal guard:

  a5=209X−1452,
  b5=−1441X/10−209,
  v5=9889(X−1).

Indeed R_d(b)=99X−1320, Phi_d(a)=231X+99 and R_d(−v)=990X−990. These identities follow by splitting the two low cap digits from powers of ten (the k=3 endpoint by the same literal short cap). True growth is F: the leading cap remains d=k+3 and the width of N is 2m+r+d−1, where m=log10 Y,r=k+3. Time4 ends in zero and is nonpal; time5 starts 2 and ends 1. The new b is negative and v positive, both outside the old internal bounds.

## 2. Simultaneous internal overlap, still separated outer scale, k≥6

Choose Y>100 P^4, or any larger powers satisfying the three signed radix-Y normalization bounds below (the supplied checker uses 10^(4k+30)). Time5 W coefficients normalize with one low borrow and no middle borrow. Its low, middle and high residues modulo P are

  r0=559X−2090, r1=910X+14519, r2=889X−9889;

the signed high P-coefficients are −v5−2, −b5−3 and a5+9 respectively, and true leading cap d=r=k+3. Reversing the three actual blocks gives additions

  Y²: P R_d(r0)+P−R_d(v5+1),
  Y:  P(R_d(r1)−P)+R_d(−b5−3),
  1:  P R_d(r2)+R_d(a5+9).

The exact padded reversals are

  R_d(r0)=19.8X−145;       R_d(r1)=915.41X+19;
  R_d(r2)=111.1X−112;     R_d(v5+1)=211.1X−111.1;
  R_d(−b5−3)=602X+1441;  R_d(a5+9)=755.9X−198.

These follow by splitting at Z=X/10, using padded width k−1 for the low block and width4 for the upper coefficient (allowing fractional R_d for v5+1). All numbers here are exact terminating rationals, not floating computations. The actual result is

  n6_sep=N(407X−2893,7018X/10−407,8778(X−1))−990X.

Thus there is a genuine new residual, not literal closure of the three-channel grammar. The signed polynomial coefficients of this result are
  40700X²−288422.2X−877.8,
  −70180X²+40293X+2893,
  −877800X²+877511.8X−407.
Its true next clock is F, leading 4 and units3, hence nonpal.

## 3. Structurally forced outer contact Y=100000X², k≥8

For the above separated n6 polynomial, consider the possible minus factor at rank ZXY where Z is a fixed power of ten and Y=10^c X². Reducing (ZX)² n6 modulo ZXY−1, the coefficient of X² is 40700+40293Z−407Z²; exact polynomial cancellation requires Z=100 (other root −1). The X coefficient then is 877.8−87780000/10^c, which vanishes for c=5. At this choice even the remaining constant is −.99, rather than zero. This is a structural polynomial cancellation motivation, not a claim of pointwise exhaustive divisor ranks.

Crucially, the separated n6 formula does not apply at the chosen Y! Actual time5 crosses the outer block boundary. Time0..4 still satisfy the necessary true block normalization bounds |signed low|,|signed middle|+1<Y, and thus their previously proved literal results remain valid: for example time3 low magnitude is <99000X², time4 middle magnitude <87000X². The leading block can have more than m digits; its real length is used.

Time5 has scaled numeral W signed coefficients
  low = −9889000X²+9887559X−2090,
  middle = 144100X²+206910X+14520,
  top = 209000X²−1442111X−9889.

The exact normalization now borrows 99 low Y-blocks, then carries +1 from the middle block. The three real digit blocks (high, middle, low) are

  W2=209000X²−1442111X−9888,
  W1=44100X²+206910X+14421,
  W0=11000X²+9887559X−2090.

Indeed the last two lie in [0,Y) for all k≥8, and W2 has width m+1=2k+6. Split each into radix-X digits, with upper padded widths5,5,6 respectively. In particular W0 uses high 11000, middle 9887558, low X−2090; W1 uses 44100,206910,14421; W2 uses 208999,X−1442112,X−9888. All are ordinary digit blocks for k≥8.

Exact decimal reversals are
  R_m(W0)=1980X²−14421.11X+11,
  R_m(W1)=12441X²+1960.2X+144,
  R_(m+1)(W2)=211100X²−111244.1X−198.
For instance rev(9887558)=8557889, rev(206910)=19602 and rev(1442111)=1112441, and the complement identity supplies the negative-low reversals. Since the true width of W2 is m+1, the reversed numeral W contributes 10R_m(W0)Y²+10R_m(W1)Y+R_(m+1)(W2). Ordinary rev(W)=rev(n) because W ends in a zero. Relative to the separated formula the actual correction is therefore +.99Y² (the −Y and +Y terms cancel). Hence

  n6_outer=n6_sep+99Y²/100.

Now Y=P Q=10Q², so Rrank=QY=10^7 X³ satisfies Y²=P Rrank. The whole family already has literal rank factor Rrank−1, since
  N(a,b,v)=(Rrank−1)(aY−b+vQ).
The exact residual −990X+.99Y² is precisely 990X(Rrank−1). This is *retention of an existing factor through real outer contact*, not a new rank. The residual can be absorbed in the quotient, giving the actual exact alternative three-channel representation
  n6_outer=N(407X−2893,−2882X/10−407,8778(X−1)).
It restores the mixed-quadrant signs b<0,v>0 but not the separation guard.

The exact quotient is
  U6=40,700,000X³−288,422,200X²−877511.8X+407,
  n6_outer=(Rrank−1)U6.
All seven rows are actual nonpalindromes, widths 6k+12,6k+12,6k+13,6k+14,6k+15,6k+15,6k+15 (calendar FGGGFF). For time0,2,3 safety follows directly from the exact computed next numeral minus twice the current one: the leading X^6 term has nonzero coefficient proportional respectively to 9−2x, 7 and 88. For time1 that leading term cancels, but the exact v2−2v1=−11(X−1) contributes the nonzero leading X^5 term. The other terms have degree at most4 (or degree5 with smaller fixed constants in the first cases); for X≥10^8 the displayed integer polynomials give strict nonzero differences. This does not invoke the original ample coefficient uniqueness guard at the outer overlap. Time4 ends zero, time5 begins2 and ends1, time6 begins4 and ends3. The integer U6 is approximately 4.07Rrank and no renewed larger rank is certified.

## Limitations

The contact is an exact positive finite example of an independently growing decimal precision train, not an all-time guard. A change of Y to JY with corresponding Q to Q/J only redistributes a fixed Rrank and the T/P geometry; it cannot establish repeated rank gain. The new alternative triple has failed old guards and must be normalized afresh before any later step. No assumption of a continuing sign pattern or perpetual factor has been made.

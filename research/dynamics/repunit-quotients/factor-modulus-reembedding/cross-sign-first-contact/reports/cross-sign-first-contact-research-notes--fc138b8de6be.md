# Variable-offset cross-sign network: exact first-contact classification and bulk-spacing obstruction

2027-01-01. Independent analytical lane following the reported #964 minus-to-plus skip. Status: rigorous paper derivations, not a compiled Lean certificate, not a proof of Lychrel existence. Original unpadded decimal reversal throughout; R_d denotes padded reversal only inside explicitly specified blocks. No scheduled tasks changed.

## 1. Disjoint rank theorem (all four signs)

Let F(n)=n+rev(n), P=10^r, r>=1. A disjoint plus source is (P+1)C with 1<=C<P; a disjoint minus source is (P-1)C with 2<=C<=P (C=1 is already palindromic). If n,F(n) are both nonpalindromes, **no 10^s+1 or 10^s-1 with s>r divides F(n)**.

For plus, C of true width d, F(n)=(P+1)S, S=C+R_d(C)<2P. This follows by reversing the two literal identical blocks, including zero padding. For minus put D=C-1 of width d. The numeral is D followed by the r-digit 9-complement of D; hence F(n)=(P-1)S, S=10^d+1+D-R_d(D)<=2P.

We use the elementary injectivity fact: two symmetric raw arrays of the same width with entries in [0,18] cannot have the same decimal evaluation unless equal. Likewise two antisymmetric raw arrays with entries in [-9,9]. Subtract arrays. At the first nonzero outer pair, strip the equal outer digits. The low difference is divisible by 10, hence has magnitude at least 10, and the reflected high difference has the same magnitude. The leading term strictly dominates the sum of the remaining terms of magnitude <=18. Contradiction. This also handles the single central coefficient.

Let g=gcd(r,s), B=10^g. The gcd of the signed factors is 10^g-1 for --; it is B+1 for ++ if both reduced exponents are odd, for +- if r/g odd and s/g even, for -+ if r/g even and s/g odd; otherwise it is 1. These formulas follow from Euclid or the exponent Bezout identity and oddness of all factors. Thus S must be a multiple of q=(10^s+target_sign)/gcd. The bound S<=2P forces s-g<=r (gcd 1 is impossible); since s-r is a positive multiple of g, s=r+g. For ++ this violates the reduced parity condition. For --, q=(BP-1)/(B-1)>P, so S=q. In the minus formula d=r is forced. Writing m=r/g gives D-R_d(D)=B+...+B^(m-1). If m>=2, this is divisible by B, so its first g signed coefficients are zero (signed decimal coefficients are in [-9,9], successively reduce mod 10). The reflected g coefficients vanish as well, bounding the evaluation in magnitude by B^(m-1)-1, contradiction. If m=1, the new minus cap is 1 and the target palindrome.

For +- put m=r/g odd, q=(BP-1)/(B+1)=(B-1)(1+B^2+...+B^(m-1)). This is a literal r-digit palindrome with only 0 and 9 digits. Since .9P<=q<P, S is q or 2q. S=q makes the target (P+1)q a palindrome. S=2q forces d=r and, by symmetric raw injectivity and extremal pair sums 0/18, C=q itself, making the source a palindrome.

For -+ put m=r/g even, A=(P-1)/(B+1)=(B-1)(1+B^2+...+B^(m-2)), q=(BP+1)/(B+1). Again S=q or 2q. S=q gives target (BP+1)A, a palindrome because A is a disjoint palindromic cap. S=2q forces d=r and D-R_d(D)=(B-1)A. By antisymmetric raw injectivity the unique signed difference is that of D=B A and R_d(D)=A; all its coefficients are extremal +/-9, forcing D itself. But D+1=P-A, so the original minus source is already palindromic.

Consequently a safe orbit cannot consist exclusively of disjoint signed-factor states: choose any starting rank and thereafter all ranks are nonincreasing, hence all numerals bounded, contradicting F(n)>n. More generally every infinite safe orbit represented in such a network needs infinitely many non-disjoint states.

## 2. Exact first-overlap normal forms

Consider a disjoint source, one actual step to its first overlap, and one further actual step to a potential larger opposite-sign factor. A first overlap for plus is cap S>=P; for minus it is S>P. We exclude palindromes at every source/intermediate/target.

PLUS: S=P+x, 0<=x<=P-2. The overlap numeral is literally 1 | (x+1)_r | x_r. Set t=number of trailing nines in x (zero if none), A=10^(r-t), K=P+x+1+10 R_r(x). The reversal of x+1 changes R_r(x) by 11*10^(r-1-t)-P, and the next physical value is
    N2=(P+1)K+11(A-P).
Since the prior cap sum C+R(C)=P+x, if t>0 the low t raw pair sums are exactly 9 with incoming/outgoing low carry 0. Leading carry 1 and raw symmetry force the high t output digits of x to be zero, with high carry 1. The two carry chains cannot meet: t<r/2. Therefore x<A, K divisible by 10^t, and 11P-10A+1<=K<11P+A.

MINUS: S=P+1+y, where d=r and y=D-R_r(D)>0 (y=0 gives palindrome P^2-1). The overlap numeral is literally 1 | (y-1)_r | (P-1-y)_r. Set t=v10(y), A=10^(r-t), K=11P+y-10 R_r(y). Reversing y-1 gives R_r(y)+P-11*10^(r-1-t); the next physical value is
    N2=(P-1)K+11(P-A).
If t>0, signed anti coefficients in [-9,9] vanish at each of the low t positions by reduction mod 10, and also at the high t reflected positions. Thus t<r/2, y<A, R_r(y)<A, K divisible by 10^t, and 11P-10A<K<11P+A.

## 3. No defectful first-contact strict cross-sign jump

Let B=10^h, h>=1, not assumed related to r. If the plus N2 is divisible by BP-1, multiply by B modulo BP-1 to obtain the exact integer equation
    (B+1)K+11BA-11 = j(BP-1).
For minus N2 divisible by BP+1, the corresponding equation is
    (B+1)K+11BA+11 = j(BP+1).
When t>0, A and K are divisible by 10^t, hence j=11 mod 10^t. Since B>=10 and A<=P/10, in both equations the bounds on K give 11<j<14: the lower expression exceeds 11BP+11P+(B-10)A-11, and the upper is at most 11BP+11P+(12B+1)A+11 <=13.31BP+11. The strict comparison with 11(BP±1) and 14(BP±1) follows (here r>=3). Neither 12 nor 13 is 11 mod 10. Contradiction. This excludes EVERY strictly higher opposite-sign factor at first contact with a nonzero trailing carry defect, even if gcd of source and target factors is 1.

## 4. Defect-free first-contact classification

Now t=0, hence N2=(P±1)K. Modulo the larger opposite-sign factor, multiplication by B gives
    (B+1)K = j(BP∓1)
with positive integer j.

PLUS: l=x mod 10 lies in 0..8. The outer raw pair sum of the preceding cap addition is l+10 (leading growth 1), and the leading padded digit of x is l or l+1. MINUS: l=y mod 10 lies in 1..9. The outer low signed difference is l-10 (positive evaluation forces positive highest nonzero signed coefficient), and the high padded digit of y is 9-l or 10-l.

Set v=l+1 for plus, v=10-l for minus. In both cases 1<=v<=9,
    1.1v-0.1 <= K/P < 1.1(v+1),
    j=10-v mod 10, 1<=j<=12.
(The upper bound follows K<11P.) Since .9 <= (BP∓1)/((B+1)P) <1, these inequalities leave only v=9,j=11, or v=4,j=6. The latter requires B=10, since for B>=100 the lower bound for j=6 exceeds 5.5P.

Exclude v=4,j=6 at B=10: for plus, K=6(10P-1)/11 requires r odd. Y=x+10R_r(x)=K-P-1=(49P-17)/11. For r=1 this is 43, not 11x. For r>=3 the numeral begins 44 and ends 53. Its symmetric raw representation of width r+1 has outer coefficient 3, low carry 0 and high incoming carry 1. The next low coefficient is 5 or 15 while the reflected high coefficient must be 13 or 14. Impossible. For minus, K=6(10P+1)/11 requires r even. Y=10R_r(y)-y=(61P-6)/11 begins 55 and ends 54, r>=2. Its antisymmetric raw representation has low coefficient -6, high coefficient 6; low outgoing and high incoming borrows both 1. The next low coefficient is 6 or -4; its reflected high equation forces the low coefficient to be 5 or 4. Impossible (including the true center when r=2).

Thus j=11. Necessarily B+1 divides 11(P±1) (same sign as source). For h>=2, the gcd formula with g=gcd(r,h) implies h|r and r/h odd for plus, even for minus: if the gcd is 1, B+1>11; if it is 10^g+1 with g<h, h/g is odd >=3 and the ratio is at least 91>11.

For h=1 the wrong parity is impossible too. In plus, Y=x+10R_r(x)=9P-2 has unique symmetric raw coefficients [8,9,...,9,8]. If r even the true central raw coefficient 9 cannot be twice a digit. In minus, Y=10R_r(y)-y=P-1 has unique antisymmetric raw coefficients [-1,0,...,0,1] (low-first). Thus y0=1 and y_i=y_(r-i) for internal digits. If r odd these pairs cancel mod 11, giving y=1 mod 11; but D-R_r(D)=0 mod 11 at odd width. Contradiction.

The only possible new cap is therefore exactly
    PLUS -> MINUS:  h|r, r/h odd,  C_new=11(P+1)/(10^h+1);
    MINUS -> PLUS:  h|r, r/h even, C_new=11(P-1)/(10^h+1).
These are necessary, not sufficient. Unlike a fixed-k proposal, h was completely unrestricted throughout. For h=1 a minus->plus jump lands on a palindrome (cap P-1). A plus->minus jump with h=1 lands at minus rank r+1 and cap P+1; the very next disjoint step yields overlap cap 10P+P, so its y=P-1 has units 9, not the required units 1 for the next strict cross-sign first-contact jump. Hence h=1 cannot support an infinite chain of these macro transitions.

## 5. Variable-spacing obstruction via periodic bulk survival

This is a distinct follow-on to the native fixed-spacing ladder. Suppose a previous strict first-contact cross-sign jump has incoming spacing g>=2, resulting in rank r. Define p=2g, E=g+100g(p+1). In the high-rank regime
    r >= 4E+2p+4,
any subsequent strict opposite-sign rank jump at the first overlap has spacing h dividing g. Thus **a bounded-spacing infinite first-contact chain is eventually fixed-spacing**; a chain with indefinitely varying spacing must avoid this high-rank regime until each later spacing change, or leave the first-contact protocol. This does not settle the fixed-spacing ladder.

Proof. Write L=10^g, T=11(L-1), M_a=sum_{j=0}^{a-1} L^(2j) (M_0=0). By the classification, the new plus cap at rank r=(2a+1)g is C=T M_a (a>=1); the new minus cap at r=(2a+2)g is C=11+L T M_a. T<L^2 for g>=2. The plus cap has p-periodic digits throughout its true width. In minus use D=C-1=10+L T M_a; its digits above the first g are p-periodic (the endpoint 10 is disjoint). Hence both have a p-periodic symmetric bulk [g,d-1-g] in low-first indexing, where d is the true cap width (D width for minus). Also C>10^(r-2g).

At every ordinary physical two-step pair F^2(n)>1.1 n: if n has nonzero units its reverse is >=10^(width-1)>n/10, otherwise F(n) has nonzero units. While the literal factor persists, this is also cap growth. As (11/10)^25>10, the first overlap must occur within 100g physical steps, or cap would exceed 10^r. Palindromes only terminate a safe phase earlier.

A p-periodic symmetric bulk [e,d-1-e] remains p-periodic on [e+p+1,d'-1-(e+p+1)] after a disjoint cap update. For plus the update C'=C+R_d(C) has raw symmetric pair sums; for minus the update D'=10^d+D-R_d(D) has raw antisymmetric differences and a leading 1 outside the bulk. The raw arrays are p-periodic in the original symmetric bulk. Carry (or borrow) propagation across one period is a monotone map of {0,1} to itself; each such map is idempotent. After at most one period the carry/borrow stream is p-periodic in the remaining bulk. Width d' is d or d+1, so restricting to the new symmetric interval with erosion p+1 is valid. This accounts for physical carries and true-width changes, rather than assuming the normalized digits equal raw coefficients.

At first overlap, the cap C'=P+x (plus) or D'=P+y (minus) has width r+1. Its bulk on [E,r-E] is still p-periodic, hence so is the shifted symmetric raw array for x+10R_r(x), or shifted antisymmetric raw array for 10R_r(y)-y, there.

The required raw arrays from the exact outgoing classification can be written explicitly. With low-first index i, for plus->minus they have endpoint coefficients 8, internal coefficient 9 at h|i, and at nonmultiples coefficient 18 when floor(i/h) is even, 0 when odd. For minus->plus endpoints -1,+1, internal coefficient 0 at h|i, and at nonmultiples coefficient +9 when floor(i/h) even, -9 when odd. To check, the first symmetric array evaluates to 10P-1-11(P+1)/(10^h+1); the second antisymmetric array to 11(P-1)/(10^h+1), by summing geometric blocks. The raw-injectivity lemma makes these exact, not a choice of representation. At h=1 these descriptions reduce to constant internal 9 or 0, respectively.

For plus, the exceptional h=r (one block) would force x=P-2 by extremal raw sums 18, so the previous cap was C=P-1, itself a palindrome, excluded. Otherwise h<=r/3 in plus, and h<=r/2 in minus. For h>=2 the interval [E,r-E-p] has >=h+1 consecutive positions under the stated high-rank bound. It contains a marker (multiple of h) and a nonmarker. The equality of raw coefficients at i and i+p forces h|p by the markers, and then p/h even by alternating nonmarker signs/values. Hence h|g. For h=1 divisibility is trivial (and the safe chain terminates as above).

The high-rank condition persists as rank increases and spacing decreases, since its RHS is monotone in g. An infinite chain with bounded spacings eventually satisfies it. Therefore all sufficiently late spacings are nonincreasing divisors, and eventually constant. No assertion of impossibility for unbounded spacing or for later-overlap jumps is made.

## Next genuine tasks

1. Study the low-rank/large-spacing regime r < 4E+2p+4, where the periodic bulk can be consumed during cap growth; determine if unbounded spacing can actually be regenerated.
2. Derive a later-contact cap map with genuinely asymmetric boundary interactions, where the first-contact classification no longer forces the reciprocal cap. The above theorems explain why searching arbitrary outgoing caps at the first contact cannot escape the reciprocal ladder.
3. Formalize the raw-injectivity, disjoint, and first-contact results in Lean 4.19.0 against the actual repository definitions. Lean/lake executables are not available in this runtime; no unchecked Lean theorem or existence claim is asserted.

An independent literal arithmetic checker for the formulas and necessary classifications is in check.py (finite regression only; none of the proofs above rely on a cap grid).

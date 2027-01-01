# Exact zero-gap cap contact, asymmetric stock birth and equal-cap renewal obstruction

2027-01-01. Paper proof, exact Python differential audit, NOT Lean-certified. No Lychrel existence witness. Read current main original definitions in [LychrelDigitSums.lean](../../../lean/P196/Foundations/LychrelDigitSums.lean), [affine-run checkpoint](../affine-run-existence-20261231/README.md), [orientation contact](../three-block-orientation-contact-20270101/README.md), and current virtual-stock quotient commit f64ae0f3ed9ba583dc5226ca86065b5860c0b72e. This lane isolates a physical cap/chamber interaction, not an abstract folded-stock scan.

## 1. Exact physical isolated-chamber map

Let R_h be padded digit reversal, H=10^h, J=10^m. Represent a genuine positive decimal integer by the concatenation

    A | 0^r | M | 0^r | B

where h>=1 is the common cap width, H/10<=A<H, 0<=B<H (padded), m>=1 is the middle width, 0<M<J, and M's first and last digits are not both zero. Thus r is the maximal common zero reserve at this cap cut. Initially r>=1. All positions are in the true decimal width 2h+2r+m; the center lies in the actual middle and is not a virtual doubled digit. Write

    P=A+R_h(B), S=B+R_h(A), T=M+R_m(M),
    g=floor(P/H), l=floor(S/H), b=floor(T/J).

Each carry flag is binary. Exact positional arithmetic gives the original step as

    P*10^(h+2r+m) + T*10^(h+r) + S.

The positive zero gaps absorb the possible single carry from each inner block, so the true growth flag is g. There are disjoint cases:

* g>=l: set d=max(g,b). The new tuple is
  (A',B',h',M',m',r')=(P,S,h+g,T*10^(d-g),m+2d-g,r-d).
  Here d is 0 or 1. The block exponents agree term by term, and the new padded middle fits because d>=b and d>=g; both caps fit because g>=l.
* g=0,l=1: the low carry occupies the first low-side zero position, destroying the common isolated reserve. The exact tuple is
  (P,S-H,h,T*10^r+1,m+2r,0).
  This also includes the immediate r=1 contact; T*10^r+1 fits because r>=1.

These formulas prove exact width and carry consistency, including arbitrary parity and the zero-reserve face. In the first case if b=1, the new middle begins with 1, regardless of g. If b=0, the sum s of the original two middle endpoint digits satisfies 1<=s<=9 (for m=1 take twice the single digit), and T ends in s, which is nonzero. In the second case the new middle ends in 1. Consequently neither case creates a new common zero pair at the specified cap cut. The new reserve is already maximal, with no hidden gain from renormalizing the middle. Palindromicity of the entire word is exactly A=R_h(B) and M=R_m(M), independent of r.

## 2. Uniform finite exhaustion

This map cannot be an infinite isolated-stock renewal. While the reserve remains positive, h+r never increases and A strictly increases after at most two clocks. More quantitatively, if B's units digit is nonzero, R_h(B)>=10^(h-1)>A/10. If B's units digit is zero, the next B has units equal to the leading digit of A, which is nonzero. Provided the next isolated clock exists, the next high cap therefore increases by at least one tenth. Across every two successive isolated transitions, A multiplies by at least 11/10. In any surviving isolated phase, A<10^(h0+r0) whereas A0>=10^(h0-1). It must reach r=0 no later than

    2*ceil((r0+1)*log(10)/log(11/10))

clocks (or earlier via low-only overflow). This is a uniform analytical bound in the initial reserve, independent of the middle width or payload. A=B is a special invariant until contact: both caps follow their own original reverse-and-add orbit, with the middle coupled only by the growth clock and reserve debit.

Application to the prior upper-face orientation construction: take j=1, a=6,7,8,9, p>=4, K=10^(p-1), Q=10^p, and seed L(aK-1,aK). Put D=2a-10 in {2,4,6,8}. At time 2 the high block is U=Q+D*K+(D-1), the low block U-Q, and the middle V+1 as in the prior checkpoint. In actual width 3p+1, the two caps of width 2 are 1D and 0(D-1), respectively. Both have a separating gap of p-3 zeros, leaving a padded middle of width p+3 whose first digit is 0 and whose last digit is D. The middle sum does not overflow (it is strictly less than (D+2)*10^(p+2)<=10^(p+3)). Both cap sums are exactly 11D<100. Thus at time 3 the source enters the equal-cap isolated family with h=2,r=p-3,m=p+3, and must subsequently reach a genuine contact. The equal-cap geometry alone cannot yield indefinite renewal. This statement does not assert that every precontact iterate is nonpalindromic.

## 3. True contact and one-clock equal-cap obstruction

At r=0, retain h,m, with m>=2. Now the block carries really interact. Set

    l=floor(S/H), C=T+l, c=floor(C/J), Z=C mod J,
    U=P+c, V=S mod H, e=floor(U/H).

The actual output is U | Z | V (with Z of width m and V of width h). If e=0 use cap width h and middle Z. If e=1 use cap width h+1: the new low cap is V+H*(Z mod10) and the middle is floor(Z/10) of width m-1. This keeps the true physical center. A positive common zero gap is reborn precisely when the resulting middle has at least two digits and both endpoints zero; strip the maximal matching zero border, with an all-zero middle handled as a separate empty/zero payload.

For flat contact, let s>0 be the sum of the source middle endpoints and k the actual incoming carry at its highest digit. The endpoint digits of Z are (s+l) mod10 and (s+k) mod10. Hence exact flat zero-gap birth iff s+l=s+k=10. For a birth of at least two zero pairs, the next-low column must have coefficient 9 (the low incoming carry is 1); the corresponding high column can emit zero only with carry 1, so k=1. Therefore s=9,l=1. Induction through the zero border proves the complete long-birth condition: all r>=2 outer reflected coefficients of the source middle equal 9, low incoming carry is 1, and the inner middle sends carry 1 into the high side of that run. These conditions are sufficient as well, since all those columns then emit zero and preserve carry 1. The additional flatness guard is P+1<H. This is an exact arbitrary-length contact rule.

Suppose now A=B and the source middle is normalized (nonzero, at least one endpoint nonzero). At flat contact, l=0 (since P=S and U<H); equality of the output caps requires c=0. Then s<=9 and the low endpoint is s>0, so no stock is reborn while keeping equal caps. At growth contact:
* l=0 implies P=S=H-1 and c=1, so U=H whereas the new low cap has residue H-1 modulo H; equality impossible.
* l=1 implies P=S>=H. Equality of high and new low cap requires c=0 and Z mod10=1. Since Z mod10=(s+1) mod10 and s>0, this forces s=10, which forces c=1, a contradiction.

Therefore the first physical contact cannot return in a single clock to the same equal-cap, positive-reserve class at the natural cap cut h+e. This excludes one-clock equal-cap regeneration, not a multi-clock unequal-cap repair or a different cap cut.

## 4. Constructive arbitrary stock birth with unequal caps

For every r>=1 there is an actual nonpalindromic contact transition

    19 | 1^r 5 8^r | 20
       --> 22 | 0^r 1 0^r | 11.

Here h=2, A=19, B=20, P=21, S=111, l=1. All reflected outer middle coefficients are 9 and the true central digit 5 gives coefficient 10. With low incoming carry 1 the outer columns emit zero, the actual center emits 1, and the final middle carry is 1. Thus c=1, U=22<100, V=11. Both source and output are nonpalindromic because their cap pairs disagree under reversal (19 vs 02, 22 vs 11). This is a genuine arbitrary-length *birth*, not a free choice of an output representative. The next isolated clock synchronizes caps to 33 and the center to 2; hence this particular family still lacks repeatable rank renewal.

## Verification and next obligation

[audit.py](audit.py), commit f89df0549fd4c2c2d5420cd5bff3363f7e9e1e91. Executed Python 3 integer tests:
- 36,651 isolated controls across all eight carry triples, checked against ordinary decimal integer reverse-and-add, exact width, normalized middle and palindrome equivalence.
- 308 original upper-face orientation seeds, 23,414 isolated transitions to actual contact, longest 156 clocks; equal caps checked at every step.
- 19,826 normalized direct contact controls, 5,508 equal-cap growth obstructions, 2,281 equal-cap flat no-birth controls, 464 stock births in mixed cases; exact original integer transition and flat birth criterion checked.
- 1,000 arbitrary-stock birth controls, both endpoints nonpalindromic.

These are finite regressions of the parameter-uniform paper formulas, not formal proof of the theorem or infinite safety. Lean/lake unavailable locally; no kernel claim. Serotine not used. No original definition changed.

Decisive next obligation: build a genuine multi-clock contact repair that generates a normalized middle with a longer q=9 reflected border, arrives with low-only cap overflow and flat high cap, then returns to the separated geometry without the equal-cap synchronization trap. The exact long-birth rule gives a concrete algebraic target and the isolated map exhausts the precontact calendar without guessing. A finite closed safe return, not a longer bounded orbit, is required.

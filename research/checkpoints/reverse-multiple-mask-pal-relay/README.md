# Arbitrary binary-mask reverse-multiple overlap into four literal Pal roles

Scope: exact original decimal reverse-and-add safe component relay for arbitrary nonuniform masks. No repeated or unbounded component is claimed. The family connects four distinct cap roles to actual reverse-multiple seeds. The masks have a genuinely varying number of overlaps; these are not a fixed trajectory search.

Let p≥6, T=10^p, and let W be a base-T word of length m+1 with binary digits w_j∈{0,1}, w_j=w_(m−j), w_0=w_m=1. Assume at least one adjacent pair of ones. Put a_j=w_(j−1)w_j (with zero padding), A=Σ_(j=1)^m a_j T^j. Thus A>0, T divides A, and a_j=a_(m+1−j). Let k∈{5,6,7,9}, C=1089k, D=1089(10−k). The four-digit reversal of C is D.

For n=C T W the true width is L=p(m+1)+4. The literal reversal is D W, so
```
y=f(n)=(CT+D)W.
rev(y)=y−99099 A/10,
z=f²(n)=2(CT+D)W−99099 A/10.
```
Here the actual first width is still L: the top block is C, and all other base-T blocks have coefficients C, D, C+D=10890 or zero. On reversal about this true width, the four-digit blocks C,D reverse to D,C, so their isolated contributions reproduce y. Adjacent-one blocks have the five-digit coefficient10890; at four-digit alignment their reversal contribution is rev(10890)/10=9801/10, rather than10890. The exact correction is −99099/10 at each such block. Reflection permutes the overlap positions because a_j=a_(m+1−j). This proves the stated reversal identity, without invoking a padded leading zero. The first two steps have clocks F,G: z has positive true top block2C (five digits) and width L+1. The exact normalized blocks of z are solo 2D or 2C, overlap 11870, or zero, with the extra a_(j+1)T/10 added to block j (since 21780−99099/10=11870.1). For p≥6 no such addition crosses a base-T block.

## Literal palindromic quotient

Use x as a digit-position variable and W(x^p),A(x^p) as the corresponding polynomials. Let H(x),J(x) be the ordinary five-digit coefficient polynomials of 2C,2D, respectively (J is zero-padded at the high end if necessary); O(x) is the polynomial of11870. The actual digit polynomial of z is exactly
```
Z(x) = (J(x)+x^p H(x))W(x^p) + (O(x)−H(x)−J(x)+x^(-1))A(x^p).
```
There is no negative exponent in the full expression since a_0=0. For the true width L+1, reflection exchanges the single-block roles and preserves the overlap indices, with five-digit within-block reflection x^4 times substitution 1/x. The raw paired sum polynomial S=Z(x)+x^L Z(1/x) therefore equals (1+x)P(x) as follows.

For a solo low block (w_j=1,w_(j−1)=0), P has the four-digit cap J_0 below; for a solo high block use H_0. These are obtained by dividing J+x^4H(1/x) or H+x^4J(1/x) by 1+x. The cap pairs are written in most-significant-first order:
```
k      J_0      H_0
5      1881     1881
6      8613     3168
7      6435     5346
9      2079     9702
```
For an overlap, the contribution to S is O(x)+x^4O(1/x)+x^(-1)+x^5. Its quotient by1+x is
```
x^(-1) + 8x + 8x² + x⁴.
```
So the literal quotient P has offset digits [0,8,8,0] in that block, and a digit1 at each of offsets −1,+4. Every zero block contributes nothing. The exponent ranges of contributions are disjoint for p≥6: each lies between offsets−1 and+4, and the first/last blocks are solo. Thus every quotient coefficient is a legal decimal digit, the true quotient width is L, and symmetry follows from (1+x)P=S and the exact reflection symmetry of S about degree L. Equivalently P is a true literal palindrome and not a signed or padded surrogate. This argument includes both actual center parities.

Evaluating at x=10 gives the original numeric identity
```
f³(n)=f(z)=11P=f(10P).
```
The second source 10P is one digit wider than n. These are actual common-future edges, not a virtual step or a claim that the first two images are equal.

## Safety

The initial n and 10P have trailing zero and positive leading digit. The first y is nonpalindromic because its literal reversal differs by the strictly positive 99099 A/10. The second z is nonpalindromic because its outer paired digit sum is 1+(2k mod10), odd for all four k. The common image 11P is also nonpalindromic. Its top cap is 11H_0 and its bottom five digits are 11J_0; the protected zero immediately below the top cap cannot carry into it (the previous digit is at most1), and the next possible marker above the bottom cap is at position≥5. Thus k5 has leading2 and final1; k6 top34848 vs reversed bottom34749; k7 top58806 vs reversed bottom58707; k9 leading1 vs final9. These comparisons are at the true width, including the additional growth for k9.

The attached independent exact integer checker constructs the quotient from these literal blocks, checks every raw sum including the true center, compares actual unpadded decimal reversals and all four edges, and rejects any palindrome among both positive sources and all images. The test masks have independent nonuniform runs and gaps; samples are not the proof of the universal formulas. Hosted receipt: PASS 192 cases, 768 actual edges, max width1213, even/odd z-center cases84/108.

This yields one true width+1 safe component connection from an arbitrary binary-mask reverse-multiple source to a literal Pal1, Pal3, Pal5 or Pal9 source. The four cap roles differ. No second parameter-changing component connection or perpetual renewal has been established, so this does not prove decimal Lychrel existence.

## Strict original Lean adapter (p≥7)

`ReverseMaskPalRelay.lean` proves `role_edge` for an arbitrary finite reflection-swapped list of Boolean-pair tiles, with fixed genuine first/last pair and at least one overlap. `mask_role_edge` specializes it to any binary palindrome mask with endpoints1 and an adjacent pair of ones, naming the original numeric source `1089*k*10^p*W`, the literal pal quotient, the full actual width bounds, all source/image nonpalindromicity, and original SafeComponent.Connected. The formal theorem assumes p≥7 to permit nonoverlapping seven-digit reversal tiles at the common-image safety check; the independent analytic proof and exact checker include p=6 as stated above. This one-column difference is explicit, and no p=6 formal result is claimed. Native strict Lean4.19 compile reports both endpoints use only propext, Classical.choice, Quot.sound.

Dependencies: `CompressedRankBridge.lean` exact blob 0ad15817952104d8324601507c50724a422ed291; `P196/Foundations/SafeComponent.lean` bff00c9c65f97cef40a8807b8231807ca9f6811c; `P196/RenewalSourceObstructions/SourceRigidity/Padded.lean` 0456b58beeaeb230fc9aafdb5a2828b7c915a956.

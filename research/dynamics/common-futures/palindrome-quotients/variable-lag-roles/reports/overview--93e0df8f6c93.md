# Pal3–Pal7–Pal5 variable-lag aliases

Scope: exact finite original decimal trajectories and alternate literal palindromic-quotient representatives. These are not an infinite connected-component proof.

Write (r=4n, n\ge2, R=10^r). A raw word is listed from outer to inner; center is the twice-central digit, or absent. As usual two integers of equal width with the same raw word have identical numerical next value: each pair contributes (q_i(10^i+10^{L-1-i})).

## Both true parities (even companion due to collaborator #966)

Define the literal palindromes
[
P_e=(7425)^{n-1}747747(5247)^{n-1},\qquad
P_o=(7425)^{n-1}79497(5247)^{n-1}.
]
The actual nonpalindromic sources are (N_e=100P_e,N_o=100P_o), widths (2r,2r-1).
Their full raw polynomial in units-first coordinate is ((1+z^2)P(z)) (palindrome reverses the appended zeros), hence ordinary raw
- even: ([7,4]9^{r-4}[14,11]), no center;
- odd: ([7,4]9^{r-5}[14,11]), center18.

Carry cut (lh) uses incoming low and outgoing high. For F, the emitted raw column is (2q+l+h'-10(l'+h)), with (l'=[q+l\ge10],h=[q+h'\ge10]). The cut path in either parity is (00\xrightarrow7 00\xrightarrow4 01\xrightarrow{9^*}01\xrightarrow{14}11\xrightarrow{11}11). Thus F emits ([14]9^{r-2}[4]) even or ([14]9^{r-3}[4],c18) odd, with true matched11 center in either case. First clock is F since raw outer7 (no overflow). Arithmetic is also directly checkable by geometric expansion:
[
N_e={100\over101}(R-1)(3R/4+53),\qquad
N_o={100\over101}(R-1)(3R/40+53).
]
For example the odd left half (A=74(2574)^{n-2}2579) with (X=10^{4(n-2)}) is ((75000000X+479)/101), its reverse ((98500000X-53)/101), and (P_o=A4\operatorname{rev}A). Both formulas give integer values by their literal palindromes. For the single next step use (f(100P)=101P).

Next is true G (q0=14): even input yields ([5,4]9^{r-3}[14],c8) odd, odd input yields ([5,4]9^{r-4}[14,13]) even, via the physical inward carry: from the S14 row q0=14, all subsequent q9 on opposite cuts, at final q4 it ends matched00 for the even input and Opp01 for the odd input (center18 consumes low carry0, emits8, and sends high carry1). For G emission low at i is ((q_i+l_i)\bmod10) and high paired with it comes from the previous source column (new high1 at i0); the odd source c18 emits its center and completes an even pair, the even source produces true center digit4. This can equally be checked by expanding the S14 integer as ((R-1)(75T+53)), where (T=10^{r-2}) even source and (10^{r-3}) odd source. Its reversal is ((R-1)(75T-57)), so the G result equals ((R-1)(150T-4)). The next F numerical common value is ((R-1)55(10^t+1)), where (t=r-1) for original even and (t=r-2) for original odd. Directly evaluate the full raw as a base-10 polynomial: for even w it is 0.55 R²+54.45 R−55, and for odd w it is 5.5 R²+49.5 R−55. This is exact for every r, even if no large divisor s is available. Canonical 75- and 55-cap representatives (75T(R-1)) and (55\cdot10^t(R-1)) have the stated numerical next values by digit reversal, since 75(R−1)=74·9^(r−2)·25 has reverse 53(R−1), and 55(R−1)=54·9^(r−2)·45 is palindromic. They are nonpals (end zeros). G intermediate has leading1 and units4; the first F intermediate has a nonempty raw9 stock and all palindromes have even ordinary raw entries. The other intermediate has raw head5 and is therefore not a palindrome. The final common value has leading5, units5, but its second raw pair is 9 (the explicit decimal starts55 and ends45). Thus it cannot be palindromic. No all-time safety is asserted.

## Earlier Pal3 rank1 (odd case only)

Set (u=n-2, B=39(09)^{2u+1}069), (C=10B\operatorname{rev}B) (concatenation). This is width (2r-1), raw ([3,12]9^{r-5}[6,15],c18). Exact F cuts (00\xrightarrow3 01\xrightarrow{12}10\xrightarrow{9^*}10\xrightarrow6 01\xrightarrow{15}11), matched11 true center18. Emits the raw of (N_o), hence (f^2(C)=f(N_o)). Its factor also follows from geometric expansion: (C=10(R-1)(43R/1000-23)/11). First two actual steps remain nonpal (raw odd entry at each endpoint).

## Alternate literal trailing rank s

Let (s\ge5) and (r=2\ell s) with integral positive (ell). For a full raw sequence (q_0,\ldots,q_{L-1}), integrate (p_i=q_i-p_{i-s}), (p_j=0) for (j<0). A valid quotient requires (0\le p_i\le9) and its last (s) computed digits zero. In that case the nonzero polynomial (p=q/(1+z^s)) is reciprocal because both q and divisor are reciprocal, so the actual integer (10^sP) represents that samefold raw. The leading/units digit of P is q0 (positive).

For either Pal7 source, the derivative ((1-z)q) has endpoint cluster ((7,-3,5)) at index0 and ((-5,3,-7)) at index (L-2). Even center cluster ((5,-3,0,3,-5)) begins at r-2; odd cluster ((5,-3,7,-7,3,-5)) begins at r-3. Reduction mod (1+z^s) cancels all coefficients when (r=2\ell s), so (p) exists as reciprocal integer polynomial of degree L-s-1. To verify genuine digits, before the center use alternating length-s blocks (749^{s-2}), (250^{s-2}), then repeat. On the final odd block, last two digits change from 0,0 to 5,2 (even) or last three to5,2,9 (odd); s>=5 keeps these positions outside residues0,1. All computed left-half digits lie0..9. The reciprocal polynomial identity supplies the remaining right half and final s zeros. Thus the Pal7 sources also have arbitrary compatible trailing ranks s (rather than merely rank2), at unchanged width and same exact next.

For the subsequent Pal5 rows, put (J=\sum_{j=0}^{\ell-1}10^{2sj}), and define the literal
[
N_{5,s}=55\cdot10^s(10^s-1)J(10^t+1).
]
The quotient by (10^s) is a palindrome consisting of repeated disjoint blocks (55(10^s-1)=54\,9^{s-2}\,45), with interblock gap s-2, and two copies separated by gap s-4 (t=r-2) or s-3 (t=r-1). Since s>=5 all gaps positive and the quotient is valid and pal. Multiplying by (1+10^s) yields raw ([5,4]9^{r-4}[14,13]) even or ([5,4]9^{r-3}[14],c8) odd, respectively; equivalently expand the raw polynomial by the geometric block identity. The numerical next is exactly
[
55(10^r-1)(10^t+1).
]
This aliases the known canonical cap (55\cdot10^t(R-1)), and all choices of s only change the representative at fixed R/width, not the future. The checker directly computes original reverse-add, true raw sequences, and literal palindrome tests for the displayed family; it does not use modular projections or a modified reversal.

## Remaining gap

The known S14 even cap path from (75\cdot10^{r-2}(R-1)) eventually reaches (11\cdot10^{r-1}(10^{r+1}-1)) after true F,G,F,G. A distinct safe common-future relation connecting it to (11\cdot10^{r-2}(R-1)) at the *same* r would create a rank migration edge, but it is not proved here. Even such a relation would need compatible subsequent r values. All aliases shown preserve the old rank parameter R in this sense.
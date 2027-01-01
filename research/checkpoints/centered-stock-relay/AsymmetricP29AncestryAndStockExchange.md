# Asymmetric P29 terminal stock: exact four-clock ancestry obstruction and contact ledger

Date 2026-12-31 Pacific. Source literal P10/B10/C10: Recovery962P29AncestralRelay.lean, exact blob d107e073c430dc7e165719cf98b99274837ad5e5. Original transducer: lean/P196/FoldedCarryTransducer/Definitions.lean. Companion executable: asymmetric_p29_ancestry_certificate.py (commit a8b6d800f34aeecab70b863861c919b2ad16b4f3). Independent Python and JavaScript enumerations agree. Status: exact finite-state arithmetic certificate with paper soundness proof, NOT Lean kernel-checked here. No Lychrel existence is established.

## 1. Four-clock ancestry exclusion for the entire new source family

Let P,B,C be the three length-29 literal phase-10 walls named P10,B10,C10 in the source above. For arbitrary independent u,v,w,r >= 0 consider the genuine odd folded target

    W = P 9^u B 18^v C 9^w [15] (1,1,1,6)^r ; center SUM 2.

Theorem (finite arithmetic certificate): no positive decimal integer can have W as the folded word after FOUR original reverse-and-add clocks. In fact for r>=2 no such four-clock path exists even before the terminal test; for r=1 no possible true center survives; for r=0 only actual center digit 5 can survive the four-clock test (not digit 1).

Proof. Use chronological clocks g in {0,1} (F,G). At ordinary folded column, state (l,h,d) is the original incoming low carry, current outgoing high carry, and previous high normalized digit (sentinel -1 for F). For input coefficient q in 0..18 and chosen next high carry b in {0,1}, let

    L, x = divmod(q+l,10)
    H, y = divmod(q+b,10).

There is precisely an ordinary transition if H=h. It has output x+y in F and x+d in G; next state (L,b,-1) in F or (L,b,y) in G. At the first column require q>0, with actual initial state (0,g,1 if g else -1). This is exactly Transition/emit in the original checker, not a modified arithmetic. Positive leading input at each clock is enforced. At each column of a product path the output of each preceding machine is the input of the next. Hence composition from the last machine backwards in that column enumerates all and only ordinary-column possibilities.

All four predecessor words have at least 86 folded pairs, since the target has at least 88 and each actual growth increases the pair count by at most one (at most two in four clocks). Therefore the first 29 target columns are ordinary in every machine. A calendar that has no composed path through that prefix is impossible, independently of the unknown suffix or center. Exact reachable state counts, using chronological order:

    depth 1: F -> 4; G -> 0
    depth 2: FF -> 16; GF -> 0
    depth 3: FFF -> 52; GFF -> 0
    depth 4: FFFF -> 0; GFFF -> 21.

An excluded last k-clock calendar cannot acquire a path by prepending another clock. Thus GFFF is the sole possible four-clock ancestry, without assuming the nominal P29 calendar remains valid. Since the final width is odd and this calendar has exactly one growth, the first source width is even. No terminal extra pair is emitted on the initial even-to-odd G, and all four machines have exactly the same folded pair count.

For the GFFF product, finite states are contained in a set of size 40*4^3. For any fixed output word T define R_T(S) as the exact one-pass successor set of product states. For arbitrary stock repetitions T^k, compute the least fixed point S* of S -> S union R_T(S). Starting with S, repeated union stabilizes because the state universe is finite; at stabilization it is exactly union_{k>=0} R_T^k(S). In particular this covers unbounded, mutually independent stock parameters rather than checking finite widths. Sequential saturations and fixed literal blocks give:

    after P:                   21
    after 9*:                 130  (8 closure rounds)
    after B:                    3
    after 18*:                  3  (1 round)
    after C:                   21
    after 9*:                 130  (8 rounds)
    after [15]:                98
    after one [1,1,1,6]:       10
    after two [1,1,1,6]:        0.

The exact terminal rule for the first G on an even source is l=h, and the new actual odd center digit is d. Each next F with actual center digit z requires floor((2*z+l)/10)=h and updates z to (2*z+l) mod 10. For r=0, the only center digit attainable by this terminal filter is 5; for r=1 no state satisfies even these true terminal equations; for r>=2 the ordinary state set is empty. In particular actual center digit 1 is impossible for ALL u,v,w,r>=0. QED, with the finite arithmetic table independently executed by two implementations.

Consequences:
* This source can be an initial finite seed and undergo the genuine five-clock flush, but it cannot occur at any orbit time >=4.
* No variable-duration return to this exact asymmetric source family is possible, even if the exterior, middle, and terminal stock multiplicities are completely changed, even if the actual clocks depart arbitrarily from the nominal calendar, even if the initial root differs.
* This also excludes bounded-root arbitrary-depth ancestry ending in this particular source family. It does NOT exclude a different source guard, a different recurrence, or the pure flush output as a checkpoint attained by a different ancestor.
* The obstruction is independent of nonpalindrome tests; it already fails exact arithmetic.

## 2. Arithmetic resource ledger for possible alternate asymmetric source

The exact pair count and full decimal digit mass (center digit counted once) of W are

    m = 88 + u + v + w + 4r,
    S = 860 + 9u + 18v + 9w + 9r.

For an odd word, N modulo 11 is the alternating sum of the folded coefficients followed by the signed center digit. Put a=(-1)^u,b=(-1)^v,c=(-1)^w. The three literal alternating sums are -12,30,30. The final cap [15]D^r plus center has inner alternating sum 14+5r. Thus

    N == -5*a*b*c*(r+3) (mod 11).

After any even-source addition every subsequent integer is divisible by 11; a growth from odd to even followed by another actual clock supplies that condition. Therefore a post-flush return to the original source would require r==8 mod 11, independent of the other stocks. Also N==5 mod 9, so an exact return would require elapsed T==0 mod 6. If both endpoints are source-shaped, G is even and

    Delta u + Delta v + Delta w + 4 Delta r = G/2,
    Delta S/9 - G/2 = Delta v - 3 Delta r.

The first follows from true width growth, the second by eliminating u,w. The exact digit-mass identity S_next=2*S-9*K (K total outgoing carries including overflow) supplies the signed flux for any candidate actual calendar. In particular increasing r by the minimum residue-preserving 11 consumes 44 folded positions unless genuine growth or other stocks pay the difference. These are necessary ledgers only; section 1 is stronger and rules out every return to this exact source.

## 3. Exact variable-clock stock exchange at the isolated 0-to-18 seam

For the new five-clock flush, the terminal segment is 0^Z 18^H at a genuinely even center, with Z=w+4, H=4r+2 using the unshifted source stock lengths above (when the old stocks are positive and the stated GFFFF flush applies). Work more generally with any positive Z,H and any exterior to the left of the zero stock.

The isolated two-sided bare seam q_i=0 for i<a, q_i=18 for i>=a satisfies q_(2a-1-i)=18-q_i. Let l_i,h_i be the physical forward/backward carry streams, x_i=(q_i+l_i)%10, y_i=(q_i+h_(i+1))%10. The extreme tails fix both carries uniquely. For an interior F/G clock g,

    q'_i=x_i+y_(i-g).

Complement-reflection exchanges the two digit streams: x_(A-i)=9-y_i and y_(A-i)=9-x_i whenever q_(A-i)=18-q_i. Hence q'_(A+g-i)=18-q'_i. The anti-reflection axis follows the real accumulated growth count, not a fixed timer. After G genuine growth clocks its doubled index is 2a-1+G.

Let L be the first nonzero coefficient and R be one plus the last coefficient not 18 of the isolated seam. On F, L decreases by either zero or one: if the high carry leaving the first nonzero is 1, the preceding zero becomes 1, otherwise that first coefficient stays positive. On G, L is unchanged because its new coefficient is q_L mod 10 plus that outgoing high carry, strictly positive; all preceding coefficients remain zero. By the exact anti-reflection, L+R=2a+G. Thus if E counts flat left-front advances,

    L=a-E,   R=a+G+E.

This gives exact left/right stock exchange, not just a velocity bound. The true folded center started at m0=a+H, and the physical pair count is m0+floor(G/2). Consequently the remaining complete centered high pairs are

    H_rem=H-ceil(G/2)-E.

The left collar bordering the zero run advances its rightmost support edge by one on each G, and zero or one on each F. Let U be its count of flat right-front advances. While both isolated front descriptions are valid, the remaining intervening zero pairs are

    Z_rem=Z-G-E-U,
    Z_rem-H_rem=Z-H-floor(G/2)-U.     (exact)

The formulas are valid before communication, and through a near-contact transition from spacers of at least two pairs; do not extend the independent-front updates after the fronts interact. The true center tracks the seam axis at the same half-growth speed: their distance in full-column coordinates stays H. A center-first depletion with an intact positive zero spacer requires Z-H >= floor(G/2)+U+1 (with an additional guard unit if a two-pair separation is required). If Z<=H then the outer zero spacer cannot outlast the high stock before contact; there is no independently timed reset of these two stocks. The exact ledger is independent of all actual future F/G choices.

A distinct obstruction for a *closed periodic anti-complement core*: if one tries to extend the bare 0/18 square wave to a periodic core with equal run length D>=3 and anti-period D, then it cannot return to the same extreme square-wave shape under the shared calendar while retaining that periodic core. For F, an output extreme coefficient forces both normalized digits to be equal (0 or9). Write the equal incoming carries as a and equal outgoing carries as b (equality follows by subtracting the two column equations). For output0 the allowed (a,b,q) are (0,0,0),(1,1,9),(0,1,10); for output18 they are (0,0,9),(1,1,18),(1,0,8). Adjacent columns swap a,b. Any run of length>=2 therefore uses only a=b, constant throughout; a neighboring long extreme run must use the same a. For a whole square wave, its F predecessor must be 0/9 or 9/18 globally, and cannot be anti-complement of period D. For G, a 0^3 followed by18 is impossible locally as an output: the first two source columns have both normalized digits0, so their carries are diagonal and constant; the next column with x=0,y=9 must have q=9, low incoming1 and high incoming0, inconsistent with the preceding diagonal zero column. This excludes a G predecessor regardless of anti-complement. Thus a pure square-wave return cannot close a regeneration merely by periodic reflection after center interaction. It does not exclude changing the spatial period, non-extreme output stocks, or a real interaction with the outer collar.

## 4. Next constructive requirement

The exact r-tile source is a dead end for a recurring checkpoint, not simply a cap needing longer simulation. An alternative physical stock regeneration law must change the source terminal tile/guard, or use a different endpoint family altogether. A candidate terminal grammar must pass the full GFFF ancestry filter (or a different exact prefix calendar for a different head), the actual center constraints, and the isolated stock ledger until real contact. The phase-4 pure flush target might have different ancestors; a nine-clock product prefix check permits GFFFGFFFF, but saturation of its long-stock transitions was not completed here, so no exclusion or existence claim is made for that target.

Lean 4.19 runtime unavailable in this execution. The Python certificate is executable, no fake Lean acceptance, no changed original definitions, and no claimed final existence theorem. To formalize, lift the finite product transition enumeration and saturation closure into the original Walk/CompleteStep system, certify finite literal sets with kernel reduction, and use a general induction on repetition counts. A Lean kernel replay remains required.

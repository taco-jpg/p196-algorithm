# Even plus contact produces a large internal zero stock

**Scope:** An exact all-parameter finite 13-clock transfer, not a time recurrence. Source is the actual even folded row (9,18,9,0)^j, j>=3. All fourteen source/arrival states are nonpalindromic. The contact leads to a three-cap polynomial with two long zero gaps, not a larger recurrent rank. No Lean proof claimed.

## Source and rank

For k=2 take d=4j-1, M=4j+1 and P=10^M. The initial folded cap (9,18,9,0)^j with its final0 deleted is a palindrome of length d and its central coefficient is0 or18 (even). Choose actual decimal digits D, length d, with opposite sums equal to this cap: for i before its center choose min(9,q_i), at the center q_i/2, after the center choose max(0,q_i-9). Then N0=(P+1)D is positive with exactly even width M+d=8j, having the desired cap followed by one paired raw0. Its first raw9 guarantees nonpalindromicity. Its G is forced by q0=9 followed by18. This raw source has no assumption about ancestry.

Put Q=10000 and S_j=(Q^j-1)/(Q-1). The actual first five arrivals, all still representable by (P+1)E, have

    E = 1089 S_j, 10890 S_j, 20691 S_j, 40293 S_j, 79497 S_j.

For the first one, D+rev(D)=1089 S_j by its paired sum carry pattern. When E=H S_j with H=aQ+b, a single decimal digit and 0<=b<Q, the true digit form is a (b+a)^(j-1) b (four-digit blocks), provided b+a<Q and a>0. If adding a to b does not carry past units, then rev4(b+a)=rev4(b)+1000a. Substitution in the padded reversed block expansion gives E+rev(E)=[b+a+10 rev4(b+a)]S_j. This accounts for the stated phases (the first E=1089 S_j simply reverses its four-digit blocks, giving 10890 S_j). At H=79497 the gate fails, but the exact next coefficient is

    E_next = 120087 S_j + 38900 Q^(j-1)+7.

This is actual digits 158999(0099)^(j-2)0094 for j>=2. At the sixth arrival N6=(P+1)E_next the cap has length M+1, causing one-digit overlap. No free clock is used.

## True contact, p4 conversion, and birth

The actual folded N6 is odd:

    [5,14,8,9] (18,18,0,0)^(j-2) [18,18,9,8,14], c10.

The next genuine F,G give

    N7: [11,8,18,9] (17,17,1,1)^(j-2) [17,17,9,18,9], c2
    N8: [2,10,17,9,8,16] (9,2,9,16)^(j-2) [8,9,8,12], even.

The true head then forces F,F,G,F. In the periodic interior the p4 body changes [9,2,9,16]→[9,6,9,12]→[9,14,9,4]→[14,4,4,14] (up to phase rotation)→uniform9. Physical finite caps survive, and

    N11: [1,4,5,2,9,14,15] (4,4,14,14)^(j-3) [4,4,15,12,16,15,8], c4
    N12: [2,8,10,5,9,9,11] 9^(4j-10) [11,6,14,11,17], c8.

Here the whole giant9 has both carry ports1, so the actual next F is a genuine matched11 zero birth. N13 is

    raw [4,17,0,12,9,9,3] 0^(4j-10) [3,14,9,4,15], c18
    integer 2906002 · 0^s · 17527982472 · 0^s · 1996082,  s=4j-10,

where juxtaposition is digit concatenation (not multiplication). Equivalently with X=10^s, the integer is 2906002·10^18 X² + 17527982472·10^7 X + 1996082.

## Exact all-parameter replay proof

Companion [even-plus-internal-zero-contact.js](even-plus-internal-zero-contact.js), exact blob `9654e28c805dac13829f0897ca1a780173e60fca`, runs ordinary BigInt reverse-add from j=3,4,5 through exactly t13 and verifies every actual decimal carry, pair emission, true center, and nonpalindromicity. For all j>=4 the j=4 trace has a repeatable four-column physical port loop at each phase, with cuts

    [4,4,4,4,4,4,4,5,5,6,7,7,7],
    actual calendar 1100010100100.

The full loop-port receipt (low,high,previous high digit on G) is

    (0,1,1), (1,1,1), (1,0,-), (1,0,-), (0,1,-),
    (1,0,9), (0,1,-), (1,1,8), (0,1,-), (1,0,-),
    (0,1,0), (1,0,-), (1,1,-).

Every loop has identical initial/final low/high; on G the delayed high digit agrees too. Inserting arbitrary repetitions of its four raw columns therefore preserves the actual bidirectional carry continuation, whole true G or F, and the unchanged physical center; the four full emitted digit pairs insert at the same cut. This is a literal local transducer proof, not induction on numerical samples. The independently computed j=5 row equals the base j=4 row with precisely one such tile inserted, both before and after every clock. At consecutive phases the prescribed cuts may differ, but their one-insertion words coincide. For words A B C and cuts adjacent to B, equality of one insertion U B=B V implies U^a B=B V^a for every a>=0 by induction. Thus the two insertion representations coincide for arbitrary repetitions; the finite local port checks compose for all j>=4. The true nonpalindrome witness in every emitted row occurs strictly before its cut, so pumping retains the witness. Source safety is from odd head9. The remaining j=3 case was checked directly in all thirteen genuine transitions. This proves the all-parameter statement with exact original arithmetic.

The new zero is internal, adjacent to a nonzero true terminal guard. While isolated on zeros a nonzero pulse's left front cannot retreat: at F a first strict-low x>0 emits nonzero at its own position, while an outward high1 creates a nonzero immediately left; at G the first contribution x%10+h is nonzero even at x10. Thus the old zero cannot simply become a terminal stock by erasing that guard in its isolated evolution. More general coupled contact or a new terminal birth is not excluded. No trajectory beyond this chosen transfer was tested. No all-time Lychrel existence claim.

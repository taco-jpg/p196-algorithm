# P3 alternating split: carry congruences and reflected-core transport

2027-01-01. Status: **paper derivation; uncompiled Lean draft**. No decimal Lychrel seed proved. The original provider is commit e525aed9f49ec68477d5c89460183713ac121f46, path [P3AlternatingAmplitudeSplit.lean](../p3-alternating-amplitude-split/P3AlternatingAmplitudeSplit.lean), blob b9461d0cbaf0782e3c4a28b668ffbab40f24b9d0 (a blob, not a commit). Its existing first eleven physical steps are unchanged. Draft continuation source is [CarryCongruence.lean](CarryCongruence.lean), initially committed at e0812e195da4ed3acf0bd6307806a1d0b43f2170.

## Exact correction for nonzero digit sum modulo 9

Use canonical width L and digits d_i counted from units. Put S=sum d_i, M=sum i*d_i, and C=sum of all outgoing carries in the original addition, including the final carry g in {0,1}. Write L'=L+g, and let y=F(n). For all n>0, including trailing-zero inputs, use the original-width padded reversal.

The raw coefficient polynomial is symmetric. Summing the column equation gives S'=2S-9C. Multiplying it by i and summing modulo 9 gives M'=(L-1)S+C mod 9. The extra digit at i=L is included in the telescoping sum. A palindrome y necessarily satisfies 2M'=(L'-1)S' mod 9. Therefore a sufficient obstruction for any source digit sum is

    C != g*S (mod 9).

This is stronger in scope than using C != 0 alone, which is the specialization S=0 mod 9.

## Actual parametric mass, width and carry table

Put k=u+2w+v. Every phase's three repeat segments have sums 27,54,27; every phase has paired lengths 3,6,3. The raw doubled center contributes center/2 to S (zero for an even word). Thus each S_t equals its listed base plus 27k and each L_t its listed base plus 6k. The carry identity determines the exact C_t as listed base plus 3k. The first eleven physical transitions come from the existing CompleteStep proofs; clock 11 below is the new direct carry derivation. No inference from a fixed-width sample is required.

| t | L base | S base | next g | C base | (C-gS) mod 9 base |
|---|---:|---:|---:|---:|---:|
|0|155|706|1|80|4|
|1|156|692|0|75|3|
|2|156|709|1|79|0|
|3|157|707|0|78|6|
|4|157|712|0|80|8|
|5|157|704|1|82|8|
|6|158|670|0|71|8|
|7|158|701|1|77|6|
|8|159|709|0|77|5|
|9|159|725|0|81|0|
|10|159|721|0|80|8|
|11|159|722|1|84|1|
|12|160|688|--|--|--|

The source mass is 706+27k, hence never a multiple of 9. In particular the multiple-of-9 criterion cannot be applied directly to this family. For the generalized criterion, add 3k to every last-column residue. The unavoidable zero clocks among 0..10 are {2,9} when k=0 mod 3, {3,7} when k=1, and {1} when k=2. This rejects an all-clock first-moment-only certificate on this specific macro, not the physical safe family. The existing safe_row certificates remain valid.

## Exact next clock, all three arbitrary reservoirs

At row 11 write q=H B T with doubled center 14, where

    H = [11,10,10,0,1,15,11,7]
    B = U^(u+7) P V^(2w+4) Q U^(v+7)
    T = [16,10,9,4,17]
    U = [18,9,0], V = [0,9,18]
    P = [17,18,18,18,18,17], Q = [1,0,0,0,0,1].

The genuine next clock is G: the final outgoing carry is 1 since q0=11. In the unfolded symmetric raw coefficients every U and V tile contributes three carries in its two physical occurrences. The endpoint reset coefficients make this independent of exterior entering bits. P contributes twelve, Q zero. H has five high coefficients, contributing ten; T has three high coefficients and its sole 9 is between a high and a low, contributing seven; the doubled center contributes one. So C=|B|+18=84+3k. The source has S=722+27k, and C-S= -638-24k = 1+3k mod 9. This never vanishes. Thus the actual next integer (row 12) is nonpalindromic, for every u,w,v, even though the source head is the exceptional 11. S'=688+27k, L'=160+6k, with true even terminal.

The draft gives seven explicit original Walks at the established cuts, repeat loops at the same ports, and the terminal extra pair coefficient 13. The genuine row 12 begins [2,3,2,1,1,7,8,9,16,8,10,...]. The true exterior and center, not freely selected clocks, determine these outputs.

## Complementary reflection remains exact through body collisions

Restrict u=v, with arbitrary w. The entire finite body B is anti-reflected: q_i+q_(a+b-i)=18 for i in [a,b], since U and V are individually anti-reflected and reverse(P) is the complement of Q. The outer adjoining coefficients 7 and 16 enforce opposite incoming carry bits into B.

For any such interval let x_i and y_i denote the increasing- and decreasing-direction normalized digits. Let l_i and r_i denote outgoing carries in those directions. Starting with opposite entering bits, the exact local identity (q+a)+(18-q+b)=19 for a+b=1 proves inductively

    l_i+r_(a+b-i)=1,
    x_i+y_(a+b-i)=9.

The body contributes exactly b-a+1 carries regardless of its internal wall collisions or any nonperiodic coefficients that preserve anti-reflection. For F, q'_i=x_i+y_i, so the same interval remains anti-reflected. For G, q'_i=x_i+y_(i-1), so [a+1,b] remains anti-reflected about the shifted center (a+b+1)/2. No fixed periodic body or bounded digit mass assumption appears in this cancellation law.

However, retaining an indefinitely growing core requires actual cap repair. For row 11 the immediate attempted G extension of the new interval to [a,b+1] fails: q'_a=8+8=16, q'_(b+1)=6+1=7, sum 23 rather than 18. This is independent of u,w,v. The surviving interval has opposite new incoming bits (from 16 and 7), but it has lost one cell. Without regeneration its finite stock cannot support arbitrarily many growths. The complement column lemma, first-moment residue obstruction and next-clock Walk are included in the draft, with no assertion of kernel verification.

## Remaining obligation

An actual all-time invariant must replenish this reflected body or handle the cap charge when the reflected interval erodes, maintaining C-gS != 0 on all relevant future exceptional clocks (or directly excluding their palindrome condition). The arbitrary-width next-clock certificate is not a return map. No positive finite root with an infinite safe orbit has been found in this work. Lean 4.19 and official lean4checker were unavailable in the authoring runtime; the new source is explicitly a draft. Do not register it as an accepted theorem until the original provider is placed on the import path and the full kernel replay and axiom audit pass.

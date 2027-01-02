# Uniform sharp multiplication-charge return; five-pair exterior theorem

2027-01-02. New independent exact finite-state theorem with original-arithmetic bridge and executed exhaustive certificate. No Lychrel existence proof. Read d0c384a524a19522b45249c5908c39fd1d463bca, the subsequent reflected-hit-mask and joint-quotient-residue-charge-saturation checkpoints, and issue 506. Public sources still report the existence problem open. This is a complementary route to the strict nonnegative-T corridor: a lost multiplication-charge guard cannot remain lost for nine consecutive states, even if there is substantial interior activity. It is not a staggered-wall graph or a repeat of the K_r nonclosure family.

## Theorem A: exterior return independent of arbitrary interior

For N=11K>0 with true product length L, put M=L-1 and pad K to M digits. Use the actual multiplication carries c_j of d0c384. For every nine consecutive original states with initial M>=10, some state has a nonzero multiplication carry in the union

    {1,...,6} union {M-4,...,M+1},

where M is the true parameter at that state. In particular no orbit can avoid multiplication carries at both exterior bands throughout nine states. No bound on interior carries, interior length, center parity, or growth calendar is assumed.

Proof. Suppose the stated carries are zero at all nine states. Then c_M=0, so the actual quotient has M digits (its highest digit equals the actual leading product digit). The exact reversed-quotient identity from d0c384 is

    h_i = a_(M-1-i) + c_(M-i) - c_(M-i+1).

For i=0,...,4 and i=M-5,...,M-1 the correction terms vanish by the hypothesis. Thus K'=K+H has the exact ordinary reversal pair sums in these ten outer quotient positions, although H can differ arbitrarily from ordinary reversal in the interior. For both caps, write the digits from outside inward; q_j is the sum of the two cap digits at depth j, j=0,...,4. The zero multiplication carries also imply that adjacent digits in each cap sum to at most 9 (the relevant outgoing multiplication carries are among the stated zero bands). Consequently

    1<=q_0<=18, 0<=q_j<=18, q_j+q_(j+1)<=18.

The low cap is computed by ordinary addition of q_0,...,q_4 with initial carry zero, giving low output digits l_0,...,l_4. The high cap is computed by scanning q_4,...,q_0 with an arbitrary incoming carry h in {0,1}, then reversing these five digits. If its final carry is 1, prepend the literal leading digit 1 and retain the first five digits; otherwise retain all five. The resulting high cap is the actual cap, including width growth, because the successor's c'_M'=0 forces its actual quotient width to equal M'. The low cap is unchanged by growth. For an actual transition between two of the supposed nine states, the two resulting caps must again satisfy adjacent-digit sums <=9. Their pointwise sums give the next q profile. The true center may create any incoming h, but never any other choice. In particular this graph is an overapproximation, not an assumption of arbitrary realizability of its paths. Width M never decreases since N strictly increases. At M>=10 the caps never overlap, including for growth.

Define S_k as all k-tuples satisfying the displayed inequalities. For each q in S_k define edges by the above scan with cap size k, rejecting any output cap with adjacent sum >9. Starting from V_0=S_k, define V_(j+1) as the vertices with an edge to V_j. Direct induction gives that V_j consists exactly of the vertices admitting a length-j graph path. Exhaustive integer recurrence gives V_8 empty for k=5. Thus nine consecutive hypothesized states would give an eight-edge path, contradiction.

This computation has a small independently reproducible certificate: project to prefixes of length k-1. On the low side the ordinary scan truncates. On the high side the omitted last pair supplies an allowed binary incoming carry to the shorter cap, including on growth. Thus projection preserves edges. For k=3 the length-eight survivors are exactly

    (1,5,0), (1,5,1), (1,10,4), (1,10,5),
    (2,10,0), (2,10,1), (2,10,3), (5,2,0).

Extending these by one digit and checking length-eight paths leaves exactly
(1,10,4,10), (1,10,4,11) at k=4. Extending these by one digit yields no length-eight survivor at k=5. Core.lean records the executable finite certificate draft using ordinary decidable reduction, no native evaluation escape. The Python enumerator independently computes the entire graphs, not only these pruned candidates.

## Theorem B: every nine consecutive states contain a positive total multiplication charge, all widths; sharp

Zero total multiplication charge is equivalent to every adjacent pair of actual quotient digits having sum <=9: incoming carry starts at zero, so this equivalence follows by induction through all multiplication columns. If all nine states were charge-free and initial quotient width >=10, Theorem A applies.

For widths 6 and 7, any eight-edge path must start with one of the eight length-eight surviving 3-profiles above. For widths 8 and 9 it must start with one of the two surviving 4-profiles above. These cap sizes specify every reflected pair, leaving at most one central digit. Enumerate all valid literal splits a+b=q_j, each digit in 0..9, the leading digit nonzero, and all ten possible middle digits for odd width. Reject sources with adjacent digit sum >=10. This enumerates every remaining actual source, not just a representative split. Test nine successive actual states using exact N+reverse(N), division by 11, and the adjacent-digit criterion. All fail to remain charge-free for nine states. For widths below six, enumerate every positive K<100000, filter charge-free initial K, and use the same exact original step. The exhaustive small-width check includes crossing width thresholds during the nine states. No finite bound on the arbitrary interior of a large quotient is used in Theorem A.

Sharpness: K=1000150 has eight consecutive charge-free states before multiplication charge becomes positive:
1000150, 1510151, 3020302, 5050505, 10101010, 11111111, 22222222, 44444444; next 88888888 has positive charge. This example hits palindromes and is NOT a Lychrel seed.

## Executed evidence

Full graph vertices, edges, and V_j cardinalities:

    k=3: 2280, 2117, [2280,1380,650,300,137,61,28,15,8,2,0]
    k=4: 27645, 20745, [27645,13440,4951,1755,635,190,45,15,2,0]
    k=5: 345819, 208113, [345819,134946,38182,10153,2601,565,64,12,0]

Literal filtered source counts at widths 6,7,8,9: 164,1328,0,700, with maximum run lengths 7,8,not applicable,6. For initial width<6: 17016 charge-free sources, maximum 7. Additional width10/11 controls for the length-seven survivor profiles: 578 and 4132 sources, maximum 8 each. All exact. Reproduce with python3 verify.py. This finite graph exhaustion proves a universal width-independent statement via the analytic cap bridge; it does not test an infinite orbit.

## Consequence and verification boundary

The original multiplication-charge guard can be treated as a recurring event rather than a hypothesis at every clock, with a sharp nine-state global return window. More strongly, a proposed infinite construction cannot hide all of its multiplication charge permanently in a growing interior while maintaining both exterior caps free of carries. To use this to prove existence one must still prove that the return clocks and the intervening clocks avoid the exact F/G hit masks, with forward closure from a finite seed. Neither recurrence of positive charge nor this finite exterior graph provides that proof. No strict T>=0 closure is claimed. This differs from the earlier aggregate outgoing-addition-carry window theorem (9bccab3d8a1f2a776c4b5123ea1e37ccb394177c), which concerns original addition carries rather than multiplication-by-11 carries.

Lean/lake unavailable in this runtime; Core.lean is an uncompiled certificate draft, not a verified full original bridge or small-width proof. Serotine registration returned AGENT_LIMIT. No Work/Codex or paid credits used. Issue 506 and the public existence problem remain open.

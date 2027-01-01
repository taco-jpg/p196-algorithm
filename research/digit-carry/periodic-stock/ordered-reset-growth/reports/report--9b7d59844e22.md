# Ordered homogeneous ancestry and the recharge reset growth bound

Status: PAPER PROOF, with four selected direct decimal arithmetic checks of the example below. Not Lean-verified, not an all-time certificate, not a proof of decimal Lychrel existence. The derivation extends the extreme-only inherited-core argument in research/checkpoints/affine-rle-stock-erosion-20261231/REPORT.md to all raw colors and uses the simultaneous ordered ancestry of all four stocks, independently of intermediate RLE rank or calendar.

## Physical definitions and inherited cores

For positive n with L actual decimal digits d_i indexed from LSD, write w=floor(L/2) and q_i=d_i+d_(L-1-i) for 0<=i<w. The center of an odd word is its actual single digit, not a pair. For addition extend q to the full L positions by reflection, doubling the actual center digit. With c_0=0, emitted digit e_i=(q_i+c_i) mod 10 and c_(i+1)=floor((q_i+c_i)/10); actual growth g=c_L in {0,1}. The next pair sum is e_i+e_(L+g-1-i), using e_L=1 when g=1.

For an arbitrary homogeneous input pair interval [a,b] with color x, both terms at next indices a+1<=i<=b-1+g are strictly after the first position of their respective full-digit intervals. Both positions lie in the true old digit word and i lies in the true new folded pair domain. If x!=9, the carry resets to h=1[x>=10] and both emitted digits equal x-9h. Hence the inherited core has color f(x)=2(x-9h). If x=9, both directional carries persist through the respective intervals; the new color is 18-9(c_low+c_high) in {0,9,18}. This includes intervals near the actual center without inventing extra pairs. If the full nine run crosses the center, the two carries agree.

After T original clocks with total G actual growths, put D=2T-G. The surviving core of [a,b] is [a+T,b-T+G], length max(0,b-a+1-D). Proof: apply the one-clock result inductively; a positive final length implies every prior core was nonempty because each step loses 1 or 2 cells. The inherited cores of disjoint initial intervals remain disjoint and ordered. For x!=9, the first image is even, and the even permutation has cycles {0}, {18}, (2,4,8,16,14,10), (6,12). A nine core can remain nine or turn to an absorbing 0 or18, but no inherited non-nine core ever becomes nine at positive time. In particular a surviving core cannot split into different colors. No restriction on intermediate rank, contacts, or physical growth calendar was used.

For disjoint designated source stocks of lengths l_1,...,l_r with K other folded pair cells, the exact number U of terminal cells outside their inherited cores is
U = w_T - sum_i max(0,l_i-D) = K + Delta w + sum_i min(l_i,D),
where Delta w=floor((L mod 2 + G)/2). Consequently, if initially all non-nine cells are covered by R maximal non-nine runs, the number of newly nine cells outside inherited old-nine cores is bounded by the corresponding uncovered cells. In particular, if there are no initial nines and R is total initial pair rank, the number of nine cells at time T is at most R(2T-G)+Delta w. A bounded initial rank cannot generate a macroscopic nine stock in sublinear time, even if rank is unbounded in the intervening trajectory.

## Ordered matching, independent of intervening rank

If r distinct terminal maximal runs each have length > U, each must contain an inherited core. There are at most r nonempty disjoint cores, each lying in only one maximal run. Hence all r survive and the matching is an order-preserving bijection. Their terminal colors are forced by their own ancestors; the terminal runs contain their whole corresponding cores. Writing l'_i for terminal run lengths and K' for the number of cells outside them:
l'_i >= l_i-D,
sum_i (l'_i-(l_i-D)) = U-K'.
These statements apply to designated nonmaximal source intervals too; terminal runs must be maximal. When using a template, absorb any fixed adjoining equal-color cells into its maximal stock lengths first.

## Application to the thick four-stock recharge

The cited report records the exact thick-loop drift (+6,-6,+6,-3) on stocks with colors (9,18,9,0). Consider k positive actual repetitions, followed by ANY actual reset of duration T, with G growths, to the same thick template and parity. Assume the stocks remain positive at the beginning of the reset and its terminal lengths dominate their lengths before the k repetitions. Normalize maximal stocks by the same fixed adjoining offsets at both ends and let K be their fixed outside pair count.

If the terminal four stock lengths exceed U, the ordered matching applies. Both nine cores must persist; the extreme cores cannot exchange colors or be supplied by a surviving nine core. The two terminal extreme lengths exceed their post-loop lengths by at least 6k and 3k. Beyond the inherited extreme cores they therefore need at least 9k+2D cells. The total available outside-core stock mass is U-K=4D+G/2. Hence
9k <= 2D+G/2 = 4T-(3/2)G.

A true head gives a second bound. For exterior q_0>=1, flat F implies q_0' = 2q_0+c_(L-1) (no overflow); growth G implies q_0'=q_0-9 if q_0>=10, or 10 if q_0=9. These formulas are for L>=2 (the thick trajectory has this). For phi(q)=floor(log2 q), F raises phi by at least 1 and G lowers it by at most 3, including exceptional 9->10. Since 0<=phi<=4, T-G<=3G+4, i.e. T<=4G+4. Thus
G >= (18k-32)/29.
G is additionally even because reset parity returns. In the matched-stock regime a reset with zero extra growth is impossible for k>=2. In particular a cofinal family with post-loop and terminal stock lengths all Omega(k) cannot reset with o(k) growth or time.

For clarity, a global conditional lower bound without assuming matching in advance is as follows. Set S=min_i l_i, Q=min_i l'_i. If a source core dies, S<=D<=7G+8. If a terminal stock is too short for ordered matching, Q<=U<=K+4D+G/2<=K+(57/2)G+32. Otherwise the matching inequality above holds. Combining the cases:
G >= max(0, min((S-8)/7, 2(Q-K-32)/57, (18k-32)/29)).
The lower bound is real-valued; take the ceiling and enforce parity for integral G. This is a necessary condition, not a reset construction. If a stock is deliberately short, the bound may be vacuous; actual contacts remain a possible mechanism. No fixed-calendar or bounded-intermediate-rank assumption appears.

## Explicit rank-collapse control using genuine physical arithmetic

For k>=1 take the even folded source q=[6] ++ [4,14,14,4]^k ++ [2]. Realize each pair by high digit min(9,q_i) and low digit q_i-min(9,q_i); append the low digits in reverse order after the high digits. This is a canonical positive nonpalindrome (outer digits 6 and0). For k=1 the exact seed is 649942005500.

On an F clock at a non-nine pair q, each incoming carry is its appropriate directional port; the pair output is 2(q-9h)+(c_low-h)+(c_high-h). The new value is 9 exactly when q=4 or14 and the two incoming bits differ. The middle pattern satisfies this because each cell's two neighbors are on opposite sides of 9, with low exterior 6 and low inner 2 completing the endpoints. True head forces F and the actual center pair yields 4. The following rows, with actual single center digits where present, are:
0: [6] ++ [4,14,14,4]^k ++ [2], even.
1: [12] ++ 9^(4k) ++ [4], even (F).
2: [3,2] ++ 9^(4k-1) ++ [14], center digit 4 (G).
3: [6,5] ++ 9^(4k-1) ++ [8], center digit 9 (F).
4: [12,10] ++ 18^(4k-1) ++ [17], center digit 8 (F).

At the G clock the nine run has low-direction carry1 and high-direction carry0. Its first boundary output is 2, its interior loses exactly one cell, and its last boundary output is14; the actual center digit is4. At the next F clock the opposite ports persist, while the right 14 pair emits two fours because its real center-side and outer-side incoming carries are both zero; the center digit becomes9. The two flanks of the remaining nine stock are now both low, so the following F converts it to18. This is an explicit rank-varying arithmetic transfer, not a recurrence. The source is nonpalindromic by its outer digits; rows 1--3 contain odd pair sums 9, and row4 contains 17. Direct integer reverse-and-add checked the first three output rows for k=1,2,10,100, and row4 for k=1. The all-k row formulas follow from the carry derivation, not these samples. No stronger project-specific Good predicate or infinite avoidance is asserted.

Next construction obligation: a contact-controlled reset that either accepts the necessary linear additional growth while all stocks remain long, or lets at least one stock become microscopic and creates a new one with a genuine head and true center. The rank-collapse control illustrates a one-way production mechanism, but its subsequent same-polarity port loss prevents using it as a recurring recharge. No actual finite-seed all-time invariant has been obtained. Local Lean/lake were absent; no compilation, kernel replay or axiom audit claimed. Serotine registration failed AGENT_LIMIT and issue 965 was inaccessible (404); relevant repository reports and instructions were read.

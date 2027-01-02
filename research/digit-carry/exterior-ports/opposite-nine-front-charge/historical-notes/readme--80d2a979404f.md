# Opp9 front charge: arbitrary-calendar law and minimum 36-macro stationary period

2027-01-01 Pacific. Independent paper proof with exact Python arithmetic checks. Not a Lean kernel proof or existence result. Builds on ../opp9-stack-head-budget-20261231/README.md and ../opp9-fixed-front-period-20270101/README.md (latest relevant commit bda46b709722ca1f6cbe72695449ac2455c25896).

## Variable-calendar charge law

Keep the persistent separated opposite-port 9 gap hypothesis of the head-budget theorem. Let k be the number of ordinary folded cells from the exterior through the left tip (inclusive). Define S = sum(q[0:k]) mod 9 and sigma=+1 for an actual low tip (0..8), -1 for an actual high tip (10..18). At the cut after that tip the ascending carry a is 0 or 1 respectively, and the descending carry b is 1-a by the opposite-port hypothesis. Thus b-a=sigma.

For a flat, the low and high digit sums on these k columns are congruent to S-a and S+b mod 9, respectively, by cancellation of all internal decimal carries modulo 9. Exterior carries are zero. Every cell discarded in a retreat has output coefficient 9, so discarding any ordered number of these cells leaves the charge unchanged. Thus S'=2S+sigma mod 9, whether there is a retreat or not.

For growth, the high digit list for the first k output columns starts with the new leading 1, and drops the last high digit p of the old k columns. The old high-side carry out is 1; hence these k high digits have sum S+b-p mod 9. The k low digits have sum S-a. The first former gap cell becomes the new tip; its folded coefficient is (9+a) mod 10 + p. Here (9+a) mod 10=0 or 9, so its residue is zero. Consequently including the new tip gives exactly S'=2S+sigma mod 9 again. This calculation does not prescribe a clock or alter the genuine center.

For any motif of m clocks that keeps the tracked gap separated:
S_m = 2^m S_0 + sum_{i=0}^{m-1} 2^(m-1-i) sigma_i (mod 9).
This is independent of front displacement, number of missed pops, and stock size. If the whole exterior prefix returns unchanged, this congruence is necessary. In particular for m divisible by 6 the signed term must vanish modulo 9. For the known FFFFGFGF recovery, signs +,-,+,+,+,-,+,- give signed term 117=0 mod 9; the charge transforms as S'=4S rather than being an automatically renewed charge. This condition neither replenishes stock nor certifies a repeat.

## Fixed-front strict GF: exact period 9 in the charge

By the previously published fixed-front reduction, finitely many nonretreat flats imply eventual GF, constant front, and constant actual tip orientation at macro boundaries. At the intermediate G clock the orientation is complemented; the F returns to the original orientation. The variable-calendar law twice gives
S_{t+1}=4 S_t + sigma (mod 9).
Its third iterate is S+3 sigma mod 9, and its ninth is S. Every residue has exact period nine (period must divide nine, but neither one nor three is possible). Any temporal prefix cycle therefore has period divisible by nine, at ANY spatial width. In particular periods 7 and 8 are impossible without a large strip search.

## Independent head cycle certificate

Use the exact ordinary GF cut transition from ../opp9-fixed-front-period-20270101/README.md. Write cut s=(a,b,c,d,p) and next s'=(a',h,c',j,p'), with
b=floor((q+h)/10), r=(q+a) mod 10+p, d=floor((r+j)/10),
a'=floor((q+a)/10), c'=floor((r+c)/10), p'=(q+h) mod 10,
y=(r+c) mod 10+(r+j) mod 10.
Start s0=(0,1,0,0,1). Enumerate only three ordinary columns (an exterior projection, not a bounded cap search), requiring both initial and final head 17 or both 18, as forced eventually by head budget. Join each triple q to triple y and repeatedly remove nodes with no predecessor or successor in the remaining set. Every vertex on a directed cycle survives this operation. For 17 the initial graph has 335 vertices / 612 edges; the surviving graph is precisely the directed cycle
(17,5,0) -> (17,6,11) -> (17,8,17) -> (17,13,14) -> (17,5,0).
For 18 the graph has 76 vertices / 75 edges; the core is empty. An actual periodic exterior therefore has period divisible by four. If the fixed front were within the first three columns, the required gap 9s would supply any missing coordinates, so periodicity would still imply periodicity of the triple.

**Combined necessary condition:** Every persistent separated Opp9 gap with finitely many nonretreat flats has an eventual fixed-front prefix temporal period divisible by lcm(4,9)=36 GF macros, i.e. 72 physical clocks. The period-nine assertion is paper arithmetic; the head-four assertion is an executed exact finite projection with the above justification. No period below 36 needs temporal-strip search for this lane. This does not exclude all larger periods, infinitely many nonretreat flats, or contact-generated gaps. No periodic prefix of period 36 is constructed.

## Additional exact spatial filter

For a cut s define U(s)=2(a-b+p)+c-d and V(s)=2(a-b+p)+c+d. The same ordinary transition satisfies
y-4q = U(s)-U(s') (mod 9),
y = V(s)+V(s') (mod 11).
Both follow directly by replacing 10 with 1 or -1 in the carry equations. At the exterior U=V=0. The tip4 end (0,1,1,1,5) has U=8, V=10; tip14 end (1,0,0,0,4) has U=10,V=10. Summing the first identity reproduces the charge recurrence. Alternating the second across k ordinary columns yields sum_i (-1)^i y_i = (-1)^k mod 11, independent of source data and orientation. Thus every periodic fixed-front word also satisfies this width-parity filter. This is a necessary constraint, not a sufficient center test.

## Status

Executed Python audit checks 3040 exact ordinary carry transitions, all 18 signed residue cycles, the complete three-column head projections, and 2312 direct decimal transitions of the prior recovery family (289 seeds, all checked nonpalindromic). No finite replay is used as an infinite proof. The persistent-gap assumption is essential; no all-time physical orbit has been found. The next constructive route should avoid periods below 36 in this lane, and use the signed charge law to target genuinely variable-calendar returns or a nonlinear contact mechanism rather than merely enlarging the temporal strip. Lean and lake absent in the local environment. Serotine join returned AGENT_LIMIT. No Work or Codex.

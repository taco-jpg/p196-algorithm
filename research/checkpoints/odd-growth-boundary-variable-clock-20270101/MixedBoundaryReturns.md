# Mixed parity, true variable-clock reentry attempt

2027-01-01. Exact finite arithmetic and original-integer controls, not an all-time proof. This continuation relaxes the disproved five-odd boundary condition to an odd outer sum at growth boundaries. It does not use AA/B coalescence, a wider cap grid, or automaton determinization.

Write each item (head pair, clocks) for the desired next growth-boundary prefix and its interval F^(clocks-1) G. Each branch starts with (1,5).

A4: ((1,5),4)
B17: ((1,4),4), ((1,10),4), ((3,10),4), ((5,6),3), ((1,5),2)
C21: ((1,4),4), ((1,10),4), ((3,10),4), ((5,7),3), ((1,6),2), ((1,5),4)
D8: ((1,6),4), ((1,5),4)

All four have actual finite positive decimal witnesses checked at every ordinary clock. They do not share a common future by construction, and no arbitrary concatenation is claimed.

## Exact scalar recharge gates

Allow an arbitrary third coefficient q in 0..18. Propagate it under each prescribed head path by the exact prefix carry equations from README, allowing both inward bits. Intermediate head pairs are unrestricted except at actual growth boundaries. No wider prefix grid is searched: this is scalar elimination on four specified macro branches.

Complete nonempty necessary scalar relations (inclusive integer intervals):
- A: 9->[13]; 10->[6..14]; 11->[5..12]; 12->[13]; 14->[13].
- B: 8,9->[3..7].
- C: 8,9->[3..12].
- D: 9,12->[3,4,9..12]; 13,14->[3..12].

In particular A+B admits only q=10,11 as a cofinal scalar core, and every B edge exits to a dead scalar state. B cannot recur in that two-branch construction. C and D restore scalar recurrence; the union of A,C,D has cofinal scalar core {8,9,10,11,12,13,14}. This is necessary only, not a terminal-realizable selection theorem.

## Exact positive all-width C21 relay with arbitrary actual tail

Let the first 20 ordinary folded coefficients be
    P=(1,5,8,4,9,9,10,11,7,4,17,13,13,6,7,14,14,6,15,6).
Take ANY actual positive decimal integer with these coefficients, true width >=40, any arbitrary finite remaining folded word and actual center; every such coefficient prefix is realizable by valid digit splits (head 1 requires leading digit 1, units 0). No condition on regularity or periodicity of the body.

For each step apply the exact prefix formula to the known current prefix with both possible inward high bits. Both give the same overflow bit. Keep the longest common prefix of their output folded words. Actual output must have that common prefix, even when the true center is immediately at the cut. By induction this is a genuine original reverse-and-add segment for EVERY actual extension of P.

The guaranteed prefix lengths for times 0..21 are
    20,19,18,17,17,16,15,14,14,13,12,11,11,10,9,9,8,8,7,6,5,5.
Every one of the guaranteed prefixes has an odd ordinary coefficient, hence the actual integer at EVERY clock (including the source) is nonpalindromic. Growth clocks are exactly 4,8,12,15,17,21, and the two-pair boundary trace is C21 above. The final guaranteed prefix is
    (1,5,8,7,4).
The three-pair head returns exactly to (1,5,8), with physical width+6. This is a positive variable-clock relay valid for arbitrarily long and nonregular arbitrary bodies, not merely a literal example.

However a second identical C21 from that final prefix is impossible even in the enlarged necessary relation: after its first four clocks there are nine possible retained five-pair prefixes compatible with boundary (1,4); after its next four clocks there are none compatible with (1,10). Thus the actual all-width relay does not regenerate itself. The obstruction uses this specific produced prefix, not a widened cap scan, and does not exclude other return calendars. It also leaves unresolved the full true-center inverse selection and the bounded-root requirement.

## Literal controls

A: 15630260230973663768856301739238570099400 -> 104728421433659931666955713006632322481750, widths 41->42.
B: 113440370540 -> 11330090001009340, widths 12->17.
C: 1360824981928870220 -> 1143022620399983017211440, widths 19->25, third coefficient 8->8, all 22 states safe.
D: 11701933864413002418902605782715157640 -> 1139625314400928028545930719015314417040, widths 38->40.

An independently checked actual mixed continuation from finite seed 102168091944037791942913750 completes C,A,A,A,A,A (41 physical clocks; all states safe), reaching 10459547281262148654578412611828558450. This is finite evidence only.

25,000 independent literal positive source tests of widths 10..40 with odd first five pair sums and arbitrary true digit splits checked 46,096 actual ordinary clocks against the original prefix projection. 457 qualifying growth intervals strictly decreased the odd-boundary rank; observed interval lengths 2,3,4,5. This is supplementary to the universal arithmetic proof.

The resulting variable-clock C/D recharge is a real finite extension of the lane, but it does not yet establish arbitrarily deep actual paths with uniformly bounded roots. No Lean kernel run available; no Lychrel existence claim.

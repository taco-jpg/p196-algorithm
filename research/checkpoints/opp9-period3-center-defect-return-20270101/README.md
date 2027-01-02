# Period-three center defect absorption and regeneration

2027-01-01 Pacific. This continues the independent Opp9 stack/contact lane after opp9-contact-period3-20270101. Exact conditional paper theorem plus literal decimal arithmetic regression; not a global existence proof or a Lean certificate.

## Construction

Use the period-three nonconstant cyclic background from the preceding checkpoint, with genuine folded raw coefficients exterior to center. Represent a center-relative terminal state by (p,c,w), where p is the last three background coefficients (at the actual final pair), c is the genuine raw center (twice the middle digit, or absent), and w replaces the final |w| background coefficients. This is a forward defect genealogy, not an enumeration of arbitrary caps. For arbitrary long periodic background, the following exact four-step terminal recurrence holds:

| state | p | c | w | next physical clock required |
|---|---|---|---|---|
| A | 9,0,18 | absent | 13 | G |
| B | 8,10,9 | 8 | 4 | F |
| C | 18,0,9 | 16 | empty | G |
| D | 9,10,8 | absent | 6 | F |
| A | 9,0,18 | absent | 13 | |

Two growths increase the pair count by one, with no increase in the terminal defect length. In particular the defect disappears at C and is regenerated at D, not a permanent fixed cap. The center-relative phase returns exactly. At fixed exterior indices, the cyclic phase rotates after each four clocks, returning after twelve clocks (three new folded columns).

## Paper verification

Let X_i=(q_i+L_i) mod 10 and Y_i=(q_i+H_(i+1)) mod 10, with L_(i+1), H_i the corresponding integer quotients by 10. At a genuine even center H_m=L_m. At an odd center D=(c+L_m) mod 10 and H_m=floor((c+L_m)/10). Flat outputs X_i+Y_i. Growth outputs X_i+Y_(i-1) at ordinary interior indices, with new raw center 2Y_(m-1) in even-to-odd growth, or appended pair D+Y_(m-1) in odd-to-even growth. These are the original decimal normalization rules, not a free alternative transformation.

The last six actual input coefficients and the exact emitted digits, using the cyclic incoming low bit at the left cut, are:

| state | actual q tail | low bit in | X | Y | central digit D |
|---|---|---|---|---|---|
| A | 9 0 18 9 0 13 | 1 | 0 1 8 0 1 3 | 9 1 8 9 1 4 | absent |
| B | 8 10 9 8 10 4 | 1 | 9 0 0 9 0 5 | 9 0 9 9 0 4 | 8 |
| C | 18 0 9 18 0 9 | 0 | 8 1 9 8 1 9 | 8 1 0 8 1 0 | 6 |
| D | 9 10 8 9 10 6 | 0 | 9 0 9 9 0 7 | 0 0 9 0 0 6 | absent |

At the left cut of these six cells the descending bit agrees with the cyclic bit in every row: 0,0,1,1 respectively. The predecessor descending digit for G is therefore the cyclic predecessor digit when the preceding background cell is present. Every complete periodic triple has a low and a high reset cell; neither directional carry depends on digits beyond the nearest reset. Consequently this computation holds with any number of additional matching periodic triples on the left, provided the incoming low carry at the relevant cut agrees. For G at C the appended pair is 6+0=6, while the cyclic background predicts 8; this is precisely the new one-cell defect. For G at A the actual new center is 2*4=8. Thus all four states follow algebraically, including the real center, and can be composed indefinitely *conditional* on sustained incoming cyclic background and the actual GF calendar. An actual complete background triple contains a raw nine, certifying nonpalindromicity on every such row.

This is not an arbitrary prescribed physical orbit: the requirement that the exterior autonomously produces GF forever and continues to supply the cyclic background is unresolved. By the earlier autonomous-head theorem, an eventually strict GF head must have growth head 17 or 18. The required next gate is an exterior interface with period dividing a multiple of twelve clocks, or a nonperiodic interface that preserves the background. The current center return needs no center stock expenditure; a bounded number of center defects is now enough.

## Executed checks

audit.js verifies the four exact terminal transitions and replays original integer addition for 11 concrete positive seeds with pair counts 50,53,...,80. Start with the phase A background ending in (9,0,18), replace first coefficient by 17 and last by 13, and split each pair into high digit max(0,q-9) and low digit q-high. This is a true positive decimal seed. For each seed the original integer orbit realizes 16 GF-alternating clocks (four complete center renewals); the actual nine-cell terminal segment and actual center agree at every row. Executed: 176 literal decimal transitions, 187 nonpalindromic rows. This finite regression does not prove that the head continues; the same simple exterior loses strict GF on clock 17. The center recurrence itself is a conditional all-time paper calculation.

Lean 4.19/lake unavailable in this environment; no kernel verification, no changes to original definitions, no Work or Codex. No decimal Lychrel existence established.

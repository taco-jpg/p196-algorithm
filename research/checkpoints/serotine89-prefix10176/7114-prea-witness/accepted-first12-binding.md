# Accepted first-12 control: exact surviving branch

This is a direct binding of entries already contained in the accepted Lean endpoint `P196.Prefix10176.FourthSixteenControl.complete_four_ancestor_first_twelve_control`. Its source SHA-256 is `8cdcda5228c18e843b3ea6ac967142dd2d83d01f2ae53df49904c0daac02cf5e`; original producing commit `1029e21446a9405eccb038153e96a870a9c7df1c`, run51675618859, job159738344466, artifact17804093404. The endpoint contains the complete `fourAncestorPairList` 和 `fourAncestorCarryList` equalities, canonical orbit rows, residues, 和 first-hit proof. Native reruns: 0. New projection theorem: none.

The seed is **1997890510**, a generic control. These are not claimed to be rows of the196 orbit. Labeling is fixed as follows:

| Row | Time | Actual value | Width | Pair prefix through fourth column |
|---|---|---|---|---|
| Y | 0 | 1997890510 | 10 | (1,10,14,7) |
| Z | 1 | 2148878501 | 10 | (3,1,9,16) |
| A | 2 | 3207666913 | 10 | (6,3,9,13) |
| B | 3 | 6404333936 | 10 | (12,7,9,7) |
| C | 4 | 12797667982 | 11 | (3,10,16,16) |
| D | 5 | 41774347703 | 11 | (7,1,14,14) |
| E | 6 | 72548695417 | 11 | (14,3,9,9) |
| F | 7 | 144008379944 | 12 | (5,8,13,9) |
| Q | 8 | 593982180385 | 12 | (10,17,6,9) |

## Ancestry 和 forward carry binding

For A/B width L=10, the selected existing A639 case is `(A3,B3,C3,carry A(L−4))=(13,7,16,1)`. A's carries at cuts6,7 are1. B's carries at cuts6,7,8 are0. Neither complementary Remaining branch applies: the actual A prefix is639, not6314 or689.

For C/D/E width W=11 和 F/Q width12, the selected forward case is `(C3,D3,E3,F3,Q3)=(16,14,9,9,9)`. The exact relevant cuts are `carry C7=1`, `carry D7=0`, `carry E7=1`, 和 `carry F8=0`. The fifth coefficient C4 is13, also already present in the accepted pair table.

## Two actual earlier nongrowth edges

The same accepted control supplies Y→Z→A at width10. Its fourth-column data are:

| Row | Fourth coefficient | Low carry at3 | High inlet at6 | High outlet at7 |
|---|---|---|---|---|
| Y | 7 | 1 | 1 | 0 |
| Z | 16 | 0 | 1 | 1 |
| A | 13 | 0 | 1 | 1 |

Thus the necessary physical fourth equations are satisfied:

`16 = (7+1)%10 + (7+1)%10`

`13 = (16+0)%10 + (16+1)%10`.

All thirteen accepted rows are0 modulo11 和 nonzero modulo3. The accepted first palindrome is at time12, value7997928297997; the clock is000100101000. This witness therefore survives the displayed ancestry, forward fourth-column, 和 two earlier nongrowth constraints. It does not establish realizability of the other abstract cases.

Y 和 Z exist here because the explicit seed supplies them. No time−7 or time−8 predecessor is inferred from FullClock. General pre-A classification requires its own explicit existence, width, 和 clock premises; no universal Y/Z prefix has been assumed.

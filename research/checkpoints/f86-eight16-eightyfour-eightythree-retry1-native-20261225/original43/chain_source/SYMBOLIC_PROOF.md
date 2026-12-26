# Symbolic removal of the Q9 = 16, Q10 = 8 branch

This source is uncompiled. Its original17 binders,14 premises and five branch implications are unchanged. Both Eight16 imports remain pending; this packet grants no native admission.

Let q be the SAME actual Q row, B its growing successor of width N = L + 1, C the next row, and D the following row. The canonical palindrome argument gives D i <= 9 for every active column.

Assume q9 = 16 and q10 = 8. The established q2 = 7, q3..8 = 9 and low q9 = 0 give:
- B3 = 17, B4..8 = 9, B9 = 6, B10 = 15.
- The actual low scan gives low B4 = ... = low B9 = 1, then low B10 = 0.
- B10 = 15 gives reflected B10 = 1. B9 = 6 then gives reflected B9 = 0, and the five preceding nines propagate this zero backwards.
- Consequently C3 is at least14, C4..8 = 9, and the actual low scan gives low C4 = ... = low C9 = 1.
- C9 = (6+1)%10 + (6+1)%10 = 14. C10 is10 or11, so reflected C10 = 1.
- Thus D9 = (14+1)%10 + (14+1)%10 = 10, contradicting D9 <= 9.

Every carry is from the same actual B/C rows. Width N >= 12 is derived from the existing L >= 17 conclusion. No independent coordinate projection or new ancestor is substituted.

The prior saved87 support contains exactly two quadruples with Q9 = 16 and Q10 = 8: (17,16,15,8) and (17,16,16,8). Removing those yields the literal85 support and forces Q10 = 9 under U10 = 17. This is static filtering of the already stored theorem alternatives, not an enumeration or a new model run.

The proof reuses the selected canonical predecessor p from the prior theorem only to invoke the accepted Q2 = 7 API. The accepted EightContinuation is used only for current-row Q3/Q4/Q5 scalar facts; none of its separate existential witnesses is joined to the selected A/P tuple. The original full A/P conclusion is returned unchanged.

Exploratory limitations: width-only symmetry observations and an initial (U10,Q9)=(14,14) line of reasoning did not establish an exclusion and are not asserted as results. No surviving85 prefix is claimed reachable, and no complete-orbit or whole-word existence theorem is claimed.

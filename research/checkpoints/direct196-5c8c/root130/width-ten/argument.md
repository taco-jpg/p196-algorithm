# Actual high1617139 width at least10 — source-only extension

The new endpoint assumes only canonicality of an actual row and its head [16,17,13,9]. It imports the already-reviewed pending two-step history, which yields a SAME-width actual [4,4,8,7] row two steps earlier and width at least9.

At width9, an incoming growing row would have width8. The complete original four-column growing equations for target [4,4,8,7] allow source heads [13,0,17,9] and [13,9,17,9]. Both have low carry4=1 and reflected carry4=0. At width8 those are the identical carry position, contradiction. Thus the actual predecessor is nongrowing at the SAME width9, and the accepted non-nine inverse fixes head [2,2,4,3].

At width9, a growing predecessor of [2,2,4,3] similarly has width8 and head [11,0,13,9] or [11,9,13,9], again low4=1/far4=0 at the same position. The actual predecessor is therefore nongrowing and the exact inverse gives [1,1,2,1] at width9. The existing accepted private CP162 theorem actual_five_family_one_one_two_small_impossible excludes this actual row with its own width>=5 and fourth<=1 guards, both immediately satisfied. That theorem is reused, not reproved.

The Lean candidate proves the middle-carry contradiction directly from actual growing emissions, three folded carry recurrences, and coefficient/carry bounds. The diagnostic finite profiles explain it but are not premises. Actual predecessor extraction uses the existing full-map previous_columns theorem. No claim is made about every high branch or all of P196.

Before native execution, reading the complete accepted previous_columns supplier exposed its exact namespace Direct196Overflow.ZeroGapASecondActual. A single qualification was corrected; original and inverse are preserved. The candidate has never yet been run by Lean. Its complete151 accepted rows remain literal; the two-step history is one explicitly pending source parent.

# SAME actual four-row frontier: six exits to five

Status: complete candidate Lean source and full imported audit; current distinct review and native verification pending.

The original actual196_ten_four_sixteen_nine_return_frontier provides the SAME four canonical predecessors p,q,r,s. It retains all admissibility facts, four adjacent clocks, complete column joins, three nongrowing widths W and the final growing width L=W-1. Its oldest prefix is [10,4+9a,7+9b,8+9c], with all bits bounded and a+b<=1.

This composition preserves the entire original statement and appends a<=c inside that SAME oldest witness. If a=0 the inequality is immediate. Otherwise a=1, and a+b<=1 gives b=0. The current actual[10,13,7] fourth>=17 theorem applies to s at clock k-4 and width L>=7. The fourth column is8+9c, so c>=1 and hence a<=c. No independently chosen predecessor or shortened history is used.

The remaining prefixes are [10,4,7,8], [10,4,7,17], [10,4,16,8], [10,4,16,17], [10,13,7,17]. Only [10,13,7,8] is removed. In particular the pre-existing width7 rule c=0 now also forces a=0; that consequence does not assert an orbit occurrence or global closure.

The single public theorem and the full explicit audit have the same3338-byte raw type and nine caller arguments. All53 original constructor fields are preserved literally before appending hac. Both imported theorems are source-reviewed but await the current native cohort; this packet does not promote them to native acceptance.

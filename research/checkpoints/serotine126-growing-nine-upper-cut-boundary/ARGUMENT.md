# Growing upper-one boundary

Status: source-only; independent review and native verification pending.

For the SAME admissible row q of width L, assume its actual full carry is 1. Let p = nextColumns q L; its actual width is L+1. At an actual position k<L, assume q[k]=9, low carry at k+1 is 0, and upper q carry at L-(k+1) is 1. The theorem proves the upper p carry at (L+1)-(k+1) is 0.

Assume the latter carry is 1. The port is advanced by an induction on the finite remaining length L-(k+1). If the remaining length is zero, the retained upper q carry is carry q 0=1, contradicting the definition of carry. In a successor step, k+1<L is proved before using any coefficient formula. The actual delayed output from q[k]=9 and its upper carry1 is zero. The actual growing emission therefore gives p[k+1]=q[k+1] mod10<=9. The SAME upper p cut with value1 forces p[k+1]=9 and its next upper cut1. The bound q[k+1]<=18 then forces q[k+1]=9. The SAME q cut forces its next upper carry1, while the low recurrence preserves low carry0. This is exactly the next induction port.

Every reflected index is expressed at its own row width. The p recurrence uses L+1; the q recurrence uses L. The two explicit subtraction identities convert only these equal indices. No update is used at k+1=L, no value outside the admissible width is assumed, and no canonical-orbit or first-hit membership is asserted.

The intended application is E -> P in the two-step incoming head34 history: k=6, E6=9, lowE7=0, upperE7=1, and the actual growing width relation. It gives upperP7=0. The earlier compatible local P-prefix control has upperP7=0 and is not contradicted.

Provider: the already accepted Foundation definitions and public iterPairs_admissible, carry_bounded, folded_delay_update, folded_emission_overflow, and folded_carry_transition. No old native proof, enumeration, payload, or compiler call occurred.

# Complete three-column necessity

Let q be the SAME canonical predecessor's paired row. Write ci=carry q i and bi=carry q(K-i). The source bounds qi<=18 and every actual carry<=1 come from canonical_step_digits. The accepted folded_carry_transition gives both low and reflected recurrences, not independently chosen ports.

For a nongrowing edge the three accepted column equations are:
3+10(c1+b0)=2q0+c0+b1;
4+10(c2+b1)=2q1+c1+b2;
9+10(c3+b2)=2q2+c2+b3.
Here c0=b0=0. The first two columns force(q0,c1,b1)=(1,0,1) and(q1,c2,b2)=(12,1,0). The third gives(q2,c3,b3)=(4,0,0) or(9,1,0). Both whole prefix words are absent from the original FwdW3 lookup.

For a growing edge, c0=0,b0=1. The accepted equations are:
3+10c1=q0+1;
4+10(c2+b0)=q1+q0+c1+b1;
9+10(c3+b1)=q2+q1+c2+b2.
The actual final carry removes q0=2 and gives q0=12,c1=1. The next column gives(q1,c2,b1)=(1,0,0) or(10,1,1). In BOTH cases the last equation reduces to9+10c3=q2+1+b2. Its true low/reflected cells give(q2,c3,b2)=(8,0,0) or(17,1,1). The inner reflected b3 remains the SAME actual bit0 or1.

# Exact existing table restriction

All six words were already looked up in the immutable original tree. The records1b3b81e0 and6fd078b3 are copied losslessly into LOOKUP_EVIDENCE. There is no new query, classifier generation or enumeration. The two nongrowing words1/12/4 and1/12/9 are absent. The growing words12/1/8,12/10/8,and12/10/17 are absent. Word12/1/17 has Some0; rank0 is membership, not absence.

Thus an actual late3/4/9 row has a genuine GROWING predecessor with the full carried data:
(q0,q1,q2)=(12,1,17);
(c0,c1,c2,c3)=(0,1,0,1);
(b0,b1,b2)=(1,0,1), while b3 is the actual bit0 or1.
The canonical output has low digits2/2/7 and high digits1/2/2. These are necessary constraints; no actual occurrence or sufficiency is claimed.

# SAME actual clock and original7 attachment

previous_columns obtains the canonical predecessor at tau-1 of the supplied actual row at tau. Width room is derived from accepted numeric196_width_bounds and canonical uniqueness. The literal existing actual_prefix_mem proof transports accepted original FwdW3 closure/init to that SAME predecessor. No membership premise is exposed to the actual caller.

The original7 oldest clock is tau=t-4>=106, so the new predecessor time is t-5>=105 and meets the original table's time100 threshold. The separate additive Actual source retains the complete previous original7 result first. It destructures the existing p/P/h/H/growing witnesses once and returns them unchanged, adding only an internal implication when the SAME oldest paired prefix is3/4/9. The original input header, old predicates, correlated ports, all overflowing alternatives and all k1..4 witnesses remain literal.

# Distinct mode scopes

The eliminated nongrowing mode is the EXTRA predecessor into the oldest3/4/9 row. Neither of the original oldest-to-next head13 modes is excluded. The original635 compatibility rows are not filtered or regenerated here. In particular the head15 branch remains untouched, and the refined head3/4/9 branch has a surviving predecessor word. All four operative incoming heads10/11/12/13 and the global k2 case remain open.

# Evidence status

The complete Lean necessity and original7 wrapper are authored, with full predicate-body/type/axiom audits. They have not been parsed, compiled or checked in this offline task. Existing accepted APIs and lookup records are reused; source-only parents retain their prior status. No host/native/PREPARE/provider action, branch, task or allowance is created.

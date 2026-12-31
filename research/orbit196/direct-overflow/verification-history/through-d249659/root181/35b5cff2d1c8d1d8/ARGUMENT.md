# Actual [15,0,6,17] five-edge history — source-only

The new Lean draft keeps the original actual `Canonical (orbit 196 t) d n` premise and n≥6. It derives, on the SAME actual predecessors,

[15,0,6,17] ←NG [7,10,2,18] ←G [16,12,9,8] ←NG [8,6,4,14] ←NG [4,3,2,7] ←NG [2,1,11,3].

The outer NG edge uses the existing head15 predecessor and NgCell inverse. The G edge uses the existing actual [7,10] mode theorem and the minus-one balance at the third output, forcing q1=12, q2=9 and reflected carry0. The fourth output18 then forces q3=8.

Incoming head16 is NG by the existing head>10 theorem. Its neutral-nine third output uses the existing exact ng_zero_zero_nine_bit helper; it yields4, not a discarded neutral alternative. Incoming [8,6] cannot be G because the existing following-output bound gives8≤6+1. Incoming [4,3,2] cannot be G: the second output3 is the minus-one case and forces source9, making the following output at least9.

The resulting history keeps five canonical clock rows, five admissibility proofs, all five nextWidth equations, every all-column map, all top carries0/1/0/0/0, and all five prefix equations. It derives5≤t and one exact width drop R+1=n, with R≥5. It adds no initial clock assumption and no fifth-coordinate restriction.

This is a forced-history reduction, not an exclusion or an actual-occurrence result. P196 remains open. The exact sources and literal full/imported audits have not been compiled because the execution host remains offline. Existing three-prefix lookups do not close the family: original [16,12,9] and the new bounded [8,6,4]/[4,3,2] lookups all return rank0. The next actual incoming mode at [2,1,11,3] remains to be attached; no assertion about that mode is included in this candidate.

The narrow prior-art search found no exact reusable endpoint for these four-coordinate guards; its precise scope is recorded separately. Existing accepted helpers are called directly, with c72 explicitly retained as an uncompiled supplier. No proof replay, object acquisition, inverse enumeration or native invocation occurred in constructing this source.

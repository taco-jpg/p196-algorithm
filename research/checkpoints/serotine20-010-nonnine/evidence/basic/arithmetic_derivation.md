# Exact source-pair formula

Status: preliminary derivation with a saved Lean draft; source review and all native stages pending.

The original shared-state quotient guards give low q=(x+low p)/10 and high q=(w+high r)/10. For x,w in 0..18 differing from9, these are sourceHigh(x),sourceHigh(w), independent of the exterior incoming bits.

For d=x%10, opposite inlet k=sourceHigh(w), and free inlet a in {0,1}, the emitted coefficient is (x+a)%10+(x+k)%10. Among choices avoiding emitted9, its minimum reset value is: d=4 gives8 when k=0 and1 when k=1; d<4 gives2*d+k; d>4 gives2*d+k-9. Residue4 uses a=0 for k=0 and a=1 for k=1, since the other choice emits9. Other nonnine sources use a=0. The two exterior bits are independently selectable; their outgoing bits are fixed by the original quotient equations. Hence the finite pair is realizable exactly when the sum of the two minima is at most9.

For x=9, the two incoming bits must agree to avoid emitted9. If w<9 they equal0 and the first reset value is9, forcing w=0. If w>=10 they equal1 and the first reset value is0, permitting every such w. Pair9,9 is realized by all carry bits1 and both emitted coefficients0. Apply symmetry for w=9.

The Lean draft Arithmetic.lean binds this formula to the literal predicate with a361-case kernel certificate, then reuses allowed_iff_realizes. This is an arithmetic form of the same agreed pair certificate; no new search, whole-word converse, or complete010 criterion is claimed.

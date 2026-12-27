# Head15 incoming cover — source proof pending native verification

The target consists of the three emitted prefixes [15,2,15], [15,11,6] and [15,11,15]. The generic theorem assumes one Admissible input row p of width L, 3 <= L, emitted head15 and the exact second/third disjunction. Its result retains all these hypotheses and records the same input's width, digits and carry correlations.

A growing step cannot emit head15: its outer law is 15 + 10*c1 = p0 + 1 with c1=floor(p0/10) and p0<=18. The nongrowing outer law, together with high0=floor((p0+high1)/10)=0, forces p0=7, c1=0 and high1=1.

At the second column the exact laws are out1+10*(c2+1)=2*p1+high2, c2=floor(p1/10), and1=floor((p1+high2)/10). They leave exactly (p1,c2,high2,out1)=(11,1,0,2) or(15,1,1,11).

At the third column the law is out2+10*(c3+high2)=2*p2+1+high3, with c3=floor((p2+1)/10), high2=floor((p2+high3)/10), and high3<=1. Keeping the target correlation leaves:
- source [7,11,7], low carries [0,0,1,0], reflected [0,1,0,0], emitted [15,2,15];
- source [7,15,12], low carries [0,0,1,1], reflected [0,1,1,1], emitted [15,11,6];
- source [7,15,17], low carries [0,0,1,1], reflected [0,1,1,0], emitted [15,11,15].

The source code obtains all these equations from the existing public folded-carry and nongrowing-emission theorems with the required in-range indices and the exact Admissible symmetry field. It preserves the entire row alternatives rather than making independent choices of digits or carries.

Input width3 is impossible. In the latter two rows, symmetry would equate source head7 to third12 or17. In the first row, the middle entry11 would have to be even by Admissible central parity. Thus4<=L is derived, not added as a premise.

The late endpoint uses the original late_prefix_mem and canonical_admissible once to return the complete generic cover and unchanged original three-prefix membership. It does not choose an actual predecessor.

The three existing FwdW3 lookups for [7,11,7], [7,15,12], [7,15,17] all return some0. Separate full0 Lean source records those exact fixed queries. They provide no negative pruning and no actual orbit witness.

The attached small scalar corroboration checks only the explicitly bounded numeric premises of four private arithmetic lemmas. It is neither a new forward closure nor a whole-row realization. Mathematical establishment awaits original Lean compilation, official kernel replay and full imported type/axiom audits. The new two-module/full0+6+7 packet remains outside fixed49. No accepted proof or original endpoint is rerun.

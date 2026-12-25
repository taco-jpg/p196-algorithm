# SAME actual-word equation comparison

Complete Lean source; native verification pending. Original decimal196 remains unresolved.

The accepted caller is OuterElevenActual196Residual.actual196_0001000_residual, source34a3ddec72410ab01f59a0d3b7ea5edc877acd58, acceptance6b3e77826252ea2b23e487a397769c4bd9d2acec. Its original actual196, canonical time/width, full0001000 和 final-palindrome premises remain unchanged. The compared zero arm gives Q1=0 和 U012=(1,7,10 or11) for the SAME U→T→R→Q.

The fixed mirrored map takes v,w,z,x from q(L−4),q(L−3),q(L−2),q(L−1), the inlet from actual carry q(L−4), 和 w′,z′,x′ from SAME nextColumns q L at L−3,L−2,L−1. The first three actual terminal carries are zero. No word, bit or index is reselected.

Accepted Support outer_chain, second_column_data 和 third_column_data give U0=1,T0=2,R0=5. U2∈{10,11} and the actual carry bound give carry U(L−2)=1, hence T1=15. Symmetry therefore gives these exact two suffix edges:

| SAME source | x | z | following x′ |
|---|---:|---:|---:|
| U |1|7|2|
| T |2|15|5|

For the original ThreeTailStep with m=false,H=true, put k=(v+inlet)/10, a=(w+k)/10, c=u/10. Its last-target equation is

    x′=(x+(z+a)/10)%10+(z+(x+c)/10)%10.

The original relation bounds imply a≤1,c≤1. The first row forces x′=8 instead of2; the second row forces x′=8 instead of5. One of two consecutive absolute times has H=true. Scalar source8e29d154 和 complete original-word companion19f29f6d formalize this exact obstruction; their full audits are e50a9533 和 d78d13a3. Boundary u is arbitrary, so rotation does not repair this fixed-map failure. Both proposed relation hypotheses remain explicit. This does not exclude the actual196 zero arm.

The positive endpoint MirroredNongrowthThreeTail.actual_nongrowth_three_tail gives the literal ThreeTailStep false false 0 for every Admissible L q, L≥4, actual carry q L=0. It retains all quantities above. H=false is the unshifted nongrowth reflected alignment; m=false is unchanged target width; u=0 is the exterior boundary.

The proof directly reuses accepted folded_emission_no_overflow, carry_bounded 和 NormalizationBridge.admissible_next. Actual recursion identifies the three high-position carries. Symmetry gives q0=x,q1=z; actual low carries are0,x/10,(z+x/10)/10. These identities discharge all three target equations. The boundary equation follows from terminal carry0. The proof explicitly retains0+e until e is replaced by0; Nat.zero_add is not treated as definitional.

Constant H=false and u=0 do not supply the alternating-H uniform-six consumer. No sixValue identity, return, quotient return, full Fields realization or original196 verdict follows. No unrelated Complete119FirstHit premise is imported.

The new source has one complete public theorem and one expanded imported audit. Its accepted closure is87 original TripleCountermodel dependencies plus unchanged Foundation:88 inputs,89 source nodes. No old proof execution is requested. The already frozen Physical2 和 Mirror2 scopes are unchanged. Source review is distinct from native acceptance.

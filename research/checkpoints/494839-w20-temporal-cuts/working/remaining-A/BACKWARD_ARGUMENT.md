# Residual original36 eight-twelve-fourteen-ten history

Status: symbolic argument checked by hand; complete Lean source in progress. No compiler, replay, census or solver execution.

Premise: original caps, independent b in {0,80,160}, actual36.take5=[13,8,12,14,10].

The same stationary35 edge fixes row35.take5=[6,4,6,7,5] 和 H35(5)=0. The first four coordinates reuse the exact EightTwelveFourteenOneCut inverses; the fifth target10 changes its last equation to2w+c=10 after the actual near quotient is zero.

The same34-to35 edge gives row34.take5=[1,p,q,r,s], p3/12, q3/12, r4/13, s1/10. The existing original34 second12 bound removes p12/q12.

For p3/q3, the same33 row begins[10,1,1] 和 its fourth is12 or16. Moving32 inversion gives source32 third0/9, fourth1/10, so the fourth output at33 is at most11. This excludes both branches.

For p3/q12, the same33 row begins[10,1,6]; fourth is2 or6. Moving32 source fourth6/15 makes output fourth at least5, leaving33 fourth6 和34 fourth13. The fifth33 is10/H33(5)=1 when34 fifth1, or15/H33(5)=0 when34 fifth10. The same32-to33 depth6 edge bounds that output by10. Equality10 forces actual32 fifth0, sixth9, H32(6)=1. The actual low carry L32(6)=0, while target H33(5)=1, contradicting the accepted moving dual at depth6. Thus p3 is wholly excluded.

For p12/q3, same33 begins[10,5,11]. Its fourth is11 when34 fourth4, or16 when34 fourth13. In the latter branch fifth33 is0 or4, whereas moving32 inversion gives source fourth7/16, fifth9/18, 和 fifth output at least8. Thus34 fourth4 和33 fourth11.

The remaining fifth33 is10/H33(5)=0 when34 fifth1, or14/H33(5)=1 when34 fifth10. In the latter branch the same32-to33 depth6 equation forces source32 fifth4, sixth9, H32(6)=1. Again L32(6)=0 and target H33(5)=1 violate the accepted moving dual. The surviving necessary history is therefore row34.take5=[1,12,3,4,1], row33.take5=[10,5,11,11,10], H33(5)=0.

The two dual witnesses use actual source32 and target33 rows, with source depth6 and target depth5. Each low carry is computed from the complete actual prefix; no carry is chosen freely or identified across depths. The source coefficient9 wrap remains explicit in all inversions. No whole residual-A exclusion or realization is asserted by this intermediate history.

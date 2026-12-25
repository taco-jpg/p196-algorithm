# One supplied predecessor: fourth physical column

Status: mathematical derivation plus finite computational check. No new Lean acceptance. Announced scope Serotine5409 / Issue481 researcher89. Original decimal196 remains unresolved.

Inputs: SAME supplied PhysicalStep Z A V L, Admissible V Z, V>=4, with the three existing ancestor alternatives: A[0..2]=[6,3,9], A3=9 or14; [6,3,14],A3=14; [6,8,9],A3=9. Reuse OnePredecessorSixHeads without reproving its first three columns. A future canonical caller must obtain every row from its actual history.

Write x=Z3, d=carry Z(V-4), r=carry Z(V-3), l=carry Z3. Original local_facts at index3 supplies r=(x+d)/10. Bounds x<=18,d<=1 are physical. In the nongrowth alternatives, the accepted low second carry is0, hence l=Z2/10. Original physical_nongrowth gives A3=(x+l)%10+(x+d)%10. The accepted third reflected cut is r=1 for A639 and A689, r=0 for A6314.

The complete correlated nongrowth solutions are:

| A head | Z2 | A3 | Z3 | l | r | d |
|---|---:|---:|---:|---:|---:|---:|
|639|9|9|9 or14|0|1|1|
|639|9|14|17|0|1|0|
|639|14|9|14|1|1|0|
|639|14|14|16|1|1|1|
|6314|17|14|6|1|0|1|
|689|4|9|9 or14|0|1|1|

Growth occurs only for A689. Reuse accepted Z0=15, Z1 in{2,11}, Z2 in{7,16}, low2 in{0,1}. Thus l=(Z2+low2)/10=Z2/10. The original shifted physical equation at index2 gives A3=(x+l)%10+(Z2+r)%10. For A3=9, q=Z2 in{7,16}, r=(x+d)/10, the only possibilities are (x,r)=(2,0) or(11,1). d remains the actual bounded physical cut, with both values possible in the local scalar domain. No false deep-cut restriction is introduced.

Each finite calculation retains the high quotient equation and the complete correlated data. The check enumerates at most38 (x,d) pairs per fixed nongrowth branch and152 (q,low2,x,d) growth tuples. It is a scalar identity check, not a seed or width census and not a realizability theorem. The complete incoming widths, clock, original first-three cuts and new correlated fourth data must remain in the Lean endpoint; V>=4 handles physical overlap explicitly.

Surviving ordinary control calibration: seed3449977025000 has Z word [3,4,4,14,11,7,14,7,11,14,4,4,3], so A689 nongrowth uses Z3=14 and d=1. Any proposed stronger absence statement must retain this witness.

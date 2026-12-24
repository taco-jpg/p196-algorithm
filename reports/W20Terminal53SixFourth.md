# Source-only: third6 bounds the same fourth by14

UNCOMPILED: canonical build, official replay 和 endpoint audit remain pending. P196 is unresolved.

For original capsB, the proposed actual endpoint gives Q[b+53][2]=6 implies Q[b+53][3]<=14 at independent offsets b=0,80,160. It uses the existing seven source52 triples 和 one actual five-cell partial edge. The displayed source fifth coefficient 和 depth5 high carry belong to that SAME original row.

Write the source prefix [13,a,z,x,y] with omitted-suffix bit c. Put l=(z+(a+1)/10)/10, h=(y+c)/10, r=(x+h)/10. Natural-number division is intended. The exact output coordinates are C=(x+l)%10+(z+r)%10 和 D=(y+(x+l)/10)%10+(x+h)%10. Existing triples yield (z,l) in {(2,0),(6,0),(11,1),(15,1)}. Under C=6, bounded symbolic arithmetic gives:

|z|l|Possible x|
|---|---|---|
|2|0|4,13|
|6|0|0|
|11|1|4,13|
|15|1|0,9|

These cases give D<=14. Equality requires x=4,y=9,c=1 和 exactly one of source triples [13,8,11], [13,17,2], [13,17,11]. No new graph, census or solver query is used.

## Preserved failed premise

The exact partial edge [13,17,2,4,9] -> [12,10,6,14], suffix bit1, refutes the proposed finite upper13. It is not a full cap or returning orbit. The corrected finite module contains this closed counterexample as an endpoint. The old incomplete upper13 adapter is retained in research/checkpoints/494839-predecessor52/six-fourth/failed-upper13/ 和 excluded from active Lean.

The saved2546 records contain228 third6 records 和 three fourth14 records, matching the classifier. Handoff650e2aaeb5bd11b2f169b2909908aa3e777db5f5 binds this diagnostic. Owner4363's separate forward draft allows fourth {12,13,14,16,17,18} 和 already requires H53(4)=0 at14. That agrees with the backward14 cases. After both gates, the proposed intersection is {12,13,14}; no exclusion of14 is claimed.

## Source contracts

[Finite source](../lean/P196/W20ScalarT240/Terminal53SixFourthFinite.lean) ca2e42e3 has the symbolic bound, equality classifier 和 partial-edge counterexample. [Actual adapter](../lean/P196/W20ScalarT240/Terminal53SixFourth.lean) e15a410c exports caps_phase53_six_fourth_le_fourteen. [Registry](../lean/registry.d/W20Terminal53SixFourth.json) contains two modules/four endpoints. Independent source reviews6e3fe19d 和295c948c passed; they grant no compilation or mathematical acceptance.

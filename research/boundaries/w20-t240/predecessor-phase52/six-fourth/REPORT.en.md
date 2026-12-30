> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/six-fourth/REPORT.md). The [preserved original](REPORT.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Source-only: third6 bounds the same fourth by14

UNCOMPILED: canonical build, official replay and endpoint audit remain pending. P196 is unresolved.

For original capsB, the proposed actual endpoint gives Q[b+53][2]=6 implies Q[b+53][3]<=14 at independent offsets b=0,80,160. It uses the existing seven source52 triples and one actual five-cell partial edge. The displayed source fifth coefficient and depth5 high carry belong to that SAME original row.

Write the source prefix [13,a,z,x,y] with omitted-suffix bit c. Put l=(z+(a+1)/10)/10, h=(y+c)/10, r=(x+h)/10. Natural-number division is intended. The exact output coordinates are C=(x+l)%10+(z+r)%10 and D=(y+(x+l)/10)%10+(x+h)%10. Existing triples yield (z,l) in {(2,0),(6,0),(11,1),(15,1)}. Under C=6, bounded symbolic arithmetic gives:

|z|l|Possible x|
|---|---|---|
|2|0|4,13|
|6|0|0|
|11|1|4,13|
|15|1|0,9|

These cases give D<=14. Equality requires x=4,y=9,c=1 and exactly one of source triples [13,8,11], [13,17,2], [13,17,11]. No new graph, census or solver query is used.

## Preserved failed premise

The exact partial edge [13,17,2,4,9] -> [12,10,6,14], suffix bit1, refutes the proposed finite upper13. It is not a full cap or returning orbit. The corrected finite module contains this closed counterexample as an endpoint. The old incomplete upper13 adapter is retained in failed-upper13/ and excluded from active Lean.

The saved2546 records contain228 third6 records and three fourth14 records, matching the classifier. Handoff650e2aaeb5bd11b2f169b2909908aa3e777db5f5 binds this diagnostic. Owner4363's separate forward draft allows fourth {12,13,14,16,17,18} and already requires H53(4)=0 at14. That agrees with the backward14 cases. After both gates, the proposed intersection is {12,13,14}; no exclusion of14 is claimed.

## Source contracts

[Finite source](Terminal53SixFourthFinite.lean.txt) ca2e42e3 has the symbolic bound, equality classifier and partial-edge counterexample. [Actual adapter](Terminal53SixFourth.lean.txt) e15a410c exports caps_phase53_six_fourth_le_fourteen. [Registry](REGISTRY.json) contains two modules/four endpoints. Independent source reviews6e3fe19d and 295c948c passed; they grant no compilation or mathematical acceptance.

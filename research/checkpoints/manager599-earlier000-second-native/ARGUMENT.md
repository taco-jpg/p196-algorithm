# Complete second-column cover for the same earlier000 clock

Module P196.Direct196Nongrowth.Earlier000SecondColumn has two checked public theorems. physical000_second_profiles takes nine explicit inputs: u, L, whole-row admissibility, L at least two, u0=1, the three actual nongrowth flags, and the actual third successor's outer pair sum10 or11. It derives V0=2, R0=5, every displayed low/reflected carry relation, all three width identities, exact SecondEquations, and the complete eight-row SecondProfiles cover. All rows and inward ports are the same physical U-to-V-to-R-to-G chain.

Write a=U1, b=V1, c=R1, s=G0, d=G1 and x,y,z for the actual reflected carries of U,V,R at L-2. Every port is bounded by one. The complete factored cover is:

| a | b | c | Additional fixed ports | s | d |
|---|---|---|---|---|---|
|4|9|9|x=1, y=1|10+z|d+9z=18|
|5|10+x|2x+y|none|10|4x+2y+z|
|6|12+x|4+2x+y|none|10|8+4x+2y+z|
|7|14|8|x=0, y=0|10|16+z|
|7|14|9|x=0, y=1|10+z|d+9z=18|
|7|15|10+y|x=1|11|2y+z|
|8|16+x|12+2x+y|none|11|4+4x+2y+z|
|9|18|16+y|x=0|11|12+2y+z|

The ten-input specialization physical000_ten_nine_profile additionally fixes G0=10 and G1=9. It derives U1=6, V1=12, R1=4, reflected inward ports x=0,y=0,z=1, and low carries at index2 equal to0,1,0. It makes no third-column claim.

These are necessary physical conditions. The factored rows are not asserted realizable, and this raw module does not supply a canonical196 history or a P196 verdict.

The original source passed the author's and independent436's source reviews. Its first native compile found two let-alias normalization mismatches in the final specialization. The only source repair adds `change carry v 2 = v 1 / 10 at hv2` and `change carry r 2 = r 1 / 10 at hr2` before the original final tuple. Both public contracts and the author's literal imported audit remain unchanged.

Compile02, exact-object official replay03, and full audit05 passed on the repaired source. Audit startup04 failed before any Lean process because the filesystem was full. One owned byte-identical Foundation copy was replaced with a link to its unchanged accepted donor, preserving the partial started record and an explicit failure report. No accepted provider was compiled or replayed.

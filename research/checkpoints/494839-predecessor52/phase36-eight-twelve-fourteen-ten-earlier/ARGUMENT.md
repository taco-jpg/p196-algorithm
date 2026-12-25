# Residual A: one backward original-row history

Status: complete source, uncompiled, unreplayed; independent source/API/math review passed at cbd11718694ca071e96539627c5cb6f7fd0c57b5. This argument accompanies exact source05aed426c9ced3c60a8d7b4a781447acf22207f1.

## Statement

Original caps plus actual36.take5=[13,8,12,14,10] force actual35.take5=[6,4,6,7,5] with H35(5)=0, actual34.take5=[1,12,3,4,1], 和 actual33.take5=[10,5,11,11,10] with H33(5)=0. The offset b is independently0,80,160. Width6 comes from the accepted original-caps theorem; the endpoint adds no width or freely chosen carry premise.

## Original35 和34

The depth3/4 projections at35 reuse the reviewed inverse equations for [13,8,12,14], fixing [6,4,6,7]. At depth5, the fourth equation forces the actual near quotient zero. The fifth equation becomes2w+c=10, giving w5,c0.

The same34 edge fixes second3/12, third3/12, fourth4/13 和 fifth1/10. The existing original34 second12 theorem bounds its third by9, removing only the second12/third12 pair.

## Original33 cases

The actual33 low head is10 with incoming low carry1. Its stationary equations leave three first-three possibilities:

- Target34 first-three[1,3,3] gives source33[10,1,1].
- Target34[1,3,12] gives source33[10,1,6].
- Target34[1,12,3] gives source33[10,5,11].

Each fourth/fifth inversion uses the actual inlet at that depth. All coefficient9 transitions are retained until the displayed output rules them out.

For [10,1,1], source33 fourth is12 or16. The SAME moving32 equations force source32 fourth1/10, making target33 fourth at most11. This removes that entire branch.

For [10,1,6], source33 fourth is2 or6. The same32 edge gives fourth output at least5, so only6 remains. Then source33 fifth is10/H33(5)=1 or15/H33(5)=0. Moving32 bounds the fifth output by10. Equality10 forces actual32 fifth0, sixth9 和 H32(6)=1. Its complete actual low prefix has L32(6)=0. Target H33(5)=1 triggers accepted moving dual at depth6. Both subcases are excluded.

For [10,5,11], source33 fourth is11 or16. Fourth16 gives fifth0/4, while SAME moving32 forces fifth output at least8. Fourth11 gives fifth10/H33(5)=0 or14/H33(5)=1. The latter case forces actual32 fifth4, sixth9 和 H32(6)=1. Again actual L32(6)=0, so accepted moving dual excludes it. The remaining fifth10 case is exactly the returned33/34/35 history.

## Identity 和 scope

The two dual applications use the SAME original32 source 和 original33 target. Source depth6 is paired with target depth5. No different-depth carry is identified, no missing suffix is constructed, 和 no earlier32-second-one theorem is assumed. The p32=1/10 alternatives 和 q32=9 implies p32=10 correlation remain explicit.

Twelve credited private helpers are byte-identical copies. Eighteen private lemmas provide the new bounded quotient algebra 和 coordinate observations; one public theorem composes the actual histories. Source inspection 和 lexical checks are not canonical acceptance. No compiler, checker, solver, census, cache installation, ledger edit or ref mutation was performed for this packet.

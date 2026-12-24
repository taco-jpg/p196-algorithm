# Pending shared-row fifth refinement

Status: complete finite source754aa8bc and actual-cap consumer4c6bdbcc; source-only review60b58079. Original42 bound source4e75 has source review59874fac. All are uncompiled/unreplayed; no new acceptance.

Source43=[11,12,A,X,Y,...], target44=[3,6,Z,W,E,...], target45=[9,7,P,T,...]. Let c=H43(5),k=H44(5),n=H43(4). The SAME physical cells satisfy
E=(Y+(X+(A+1)/10)/10)%10+(Y+c)%10,
T=(E+(W+Z/10)/10)%10+(W+(E+k)/10)%10,
(Y+c)/10=n.
These are Terminal43FifthFinite.FifthEquations. two_edges_fifth_equations derives them from the actual43/44 partial edges.

The finite necessary cases are:
A=(10,5;1,11;n0): T2 gives(Y,c)=(0,0) or(4,1); T6 gives(2,0) or(6,1).
B=(14,10;10,2;n1): T2 gives(9,1); T6 gives(11,1) or(16,0).
C=(14,15;10,11;n0): T2 gives(4,0) or(9,0); T6 gives(1,1) or(6,0).
E=(10,7;1,15;n0): T12 gives(3,0) or(7,1).
F=(14,12;10,6;n1): T12 gives(12,1) or(17,0).
All use coefficients<=18, separate bits<=1 and explicit quotient normalization. Six endpoints are complete in the saved finite source. No enumeration executed.

Original42 bounds the SAME Y: A>=2,B<=14,C>=8,E>=4,F<=16. Their intersection leaves eight cases:
A T2/Y4/c1; A T6/Y2/c0; A T6/Y6/c1;
B T2/Y9/c1; B T6/Y11/c1;
C T2/Y9/c0; E T12/Y7/c1; F T12/Y12/c1.
The complete actual-cap consumer4c6bdbcc uses actual partial guards, actual43 high-carry recursion at4, the five-case profile and actual45 HeadProfile. Its independent source review confirms the SAME E44 and actual suffix inlets remain linked.

Separate source-only continuation, saved as Terminal43NineCut and Terminal48B14SevenProfile, but not part of this eight-case theorem: A T6/Y2/c0 gives actual43[11,12,10,5,2] with H43(5)=0. Original42 then forces fourth12,fifth9,H42(5)=0,L42(5)=1. Source42 clock1/move0 allows the existing StationaryNineTail.stationary_nine_tail_impossible atd5, after its own actual acceptance, to exclude the SAME42->43 edge, including width5. This would leave seven cases. Do not reprove the existing induction or select unrelated carries.

No cap realization, complete B14 exclusion,196-orbit capture or P196 verdict is claimed.

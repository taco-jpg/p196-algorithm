# Surviving A1 next-column direction

Working symbolic argument only; no compiler, solver, census or native action.

After the original unique A1 earlier history and source85c545, the same rows satisfy:
21.take7=[9,5,13,6,7,7,6],H21(7)=1;22.take7=[18,11,6,13,14,14,13];
23.take7=[16,11,8,10,9,10,9],H23(7)=0;
24.take7=[14,3,18,1,0,1,9],H24(7)=1;
25.take6=[8,12,10,1,1,11],H25(6)=0;
26.take6=[17,5,1,3,3,2];
27.take6=[14,13,6,4,6,5],H27(6)=0;
28.take6=[9,7,13,8,12,10]; actualH29(5)=0.

Let X=23eighth,U=24eighth,G=25seventh,R=26seventh,W=27seventh,Z=28seventh. All carries below are distinct actual original-row carries.

H27(6)=0 givesW+H27(7)<10. W9 forcesH27(7)=0,Z18 and original29sixth10, contradictingH29(5)=0. ThusW<=8. The original26 coordinate R%10+(2+(R+H26(7))/10)%10=W givesR<=6 or10<=R<=15. Original25 H25(6)=0 and its stationary coordinate giveG<=7,G!=3,G4=>H25(7)=1,G7=>H25(7)=0. The validG9/H25(7)=0 crossing emitsR9 and is excluded by the R domain.

H24(7)=1 gives(U+H24(8))/10=1. The original24 moving coordinate yieldsG=U%10, henceU=G+10. The U9 crossing is excluded only after the R-domain argument. H23(7)=0 givesX+H23(8)<10 andU=(X+1)%10+(X+H23(8))%10. Survivors:
(X,H23(8),U,G)=(4,1,10,0),(5,0,11,1),(5,1,12,2),(6,1,14,4),(7,0,15,5),(7,1,16,6),(8,0,17,7).
The fourth tuple hasH25(7)=1; the last hasH25(7)=0. NoH26(6) premise is chosen.

These paired23/24 tails excludewidth8 internally: scalar23=4/16/10 leavesonlyb0/X4, whose paired24eighth10 differsfromscalar24=8. Source20depth9 is therefore available.

Original21.take7=[9,5,13,6,7,7,6] gives20.take8=[12,15,9,3,q,r,z,u],q3/12,r4/13,z3/12,u3/12. Its next moving coordinate is<=13. Combine9<=21eighth<=13,actualH21(7)=1,the original21 stationary coordinate,and original22 coordinate to get:
(21eighth,H21(8),22eighth,23eighth)=(9,1,9,4),(10,0,0,4),(10,1,1,5),(11,0,2,6),(11,1,3,7),(12,0,4,8).
The first tuple also requiresH22(8)=1. Both tuple groups share the same actualX.

Candidate precise eighth-history refinement; no wholeA1 exclusion or chosen inlet. Full original-row Lean adapters remain to be authored and reviewed.

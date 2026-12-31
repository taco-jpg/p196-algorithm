# Preliminary shared-fifth obstruction for the141045 and5659 branch

Status: MATHEMATICAL_ARGUMENT / LEAN_SOURCE_IN_PROGRESS. Not native acceptance.

Frontier identified this consequence while composing the existing6959,141045 and5659 source histories with the new15327 whole history. Root separately checked the following scalar argument. Frontier owns the actual Lean formalization; no43/21 continuation is required.

Use A for the SAME actual6959 row, V for its growing15327 predecessor, U for V's nongrowing7111013 predecessor, and W for U's growing[16,13,6+9b,7+9c] predecessor. Write X=A(4), Y=V(4), Z=U(4).

1. The full15327 candidate gives Z<=9. W's growing emission gives
   Z=(W(4)+c)%10+(7+9c+f)%10.
   For bits c,f, the second summand is at least6, so6<=Z<=9.

2. U's physical low cut4 is1 and far cut4 is0. If h is its next reflected carry, then
   (Z+h)/10=0,
   Y=(Z+1)%10+(Z+h)%10.
   For Z6/7/8 this gives Y13..18. For Z9 it forces h0 and Y9. Thus Y=9 or13<=Y<=18.

3. V's physical low cut4 is0, far cut4 is a, and V(3)=7. Hence
   X=Y%10+7+a.
   The SAME reflected carry equation forces a1 when Y>=13. These cases give X11..16. If Y9, both a0/a1 remain and give X16/17. Therefore11<=X<=17.

4. The existing whole141045 history contains this SAME6959 row A with far cut4=0. Its next reflected carry is nonnegative, so the physical reverse equation gives X<=9. This contradicts11<=X.

The141045 can/head-only exclusion should then feed the existing5659 whole history on its identical141045 predecessor. Every fifth-column index requires the already derived own-width bounds; no different existential row may be substituted.

Source context:
- generic6959:4d32e25293bb11497a9a0c14ec2ccdb68d2a8c73
-141045 whole history:2f522a5f50cf2e0d1fef2f7d10a616955179ff09
-5659 terminal history:5a0d91fe183da7858cf4c8597cc4abb3593a7f32
-15327 whole history:18e516e9fa900b55c5be3817ddcd4783b27ab8cb
- complete5659 source packet:6e679434bbdd06c70ac4cc9d42ec18c0174f72a3
- distinct5659 source peer:b5f4d36489e3e5e4348ceec6320b70e0ea989290
- distinct15327 source peer:bf51b12583c6ba090879e7ae5902defa3f86abbd

These candidates and their pending prerequisites have not yet acquired native acceptance. No global565 classification or P196 resolution is claimed by this argument.

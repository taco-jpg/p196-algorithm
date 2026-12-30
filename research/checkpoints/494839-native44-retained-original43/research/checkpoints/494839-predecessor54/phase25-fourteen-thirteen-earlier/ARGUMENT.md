# Original25[8,12,14,13]: forced actual23/24 histories

Status: complete source; independent review, compilation, canonical replay and endpoint audit pending.

## Exact statement and actual rows

Premises are the original caps predicate, one independent offset b=0/80/160, and actual25.take4=[8,12,14,13]. There is no additional width, inward carry, later31 or residual36 hypothesis. Accepted WidthSix supplies each required crop. The conclusion is SAME24.take5=[14,3,18,5,8], SAME23.take5=[16,11,8,12,13], and actualH23(5)=1. This is a necessary profile, not a complete exclusion.

## Fixing the actual24 fourth and fifth

The existing actual24 profile gives second24=3 and third24 z=9 or18. The same moving24 depth4 equation producing third25=14 is
(w+z/10)%10+(z+(w+c)/10)%10=14.
For z=9 it forces w=5. For z=18 it permits w=5 or14, but the reviewed original24 third18 bound gives w<=13. Therefore fourth24=5.

The same moving24 depth5 equation producing fourth25=13 then forces fifth24 v=8 or17. Its inlet is the actual depth5 carry, distinct from the depth4 carry used above.

## Removing third24=9 through the SAME22 row

The existing actual23 second11/H23(2)=0 profile and stationary23 depth3 equation yield either third23=4 or9, in both cases H23(3)=0. The same next edge producing fourth24=5 yields fourth23=2, with H23(4)=1 in the third4 case and0 in the third9 case.

If third23=4, stationary23 depth5 with fifth24 in{8,17} forces fifth23>=14. On the SAME earlier22 row, second22=11 and output third23=4 force third22=2 or11. Output fourth23=2 then forces fourth22=0, or fourth22=9 with the actual next quotient1. In the first case the next high summand is at most1; in the second, the coefficient9 crossing makes that high summand exactly0. Thus fifth23<=10, contradicting>=14. The coefficient9 case is retained.

If third23=9, the same22 depth5 equations force third22=7 or16. The next high summand is at least6, so fourth23>=6, contradicting fourth23=2. The entire third24=9 branch is excluded using original rows and their correlated quotients.

## Surviving third24=18 and the exact fifth

The same stationary23 third equation now gives third23=8 and H23(3)=1. Fourth24=5 then gives fourth23=12 and H23(4)=1. The next stationary equation, with fifth24=8 or17, gives
(fifth23,H23(5),fifth24)=(13,1,8) or(18,0,17).
The valid coefficient9/carry1 crossing is explicitly considered before these linear branches.

The SAME22 depth5 equations producing third23=8 and fourth23=12 force third22 in{6,15} and fourth22 in{6,15}. The next high summand is at most7 and the low summand at most9, so fifth23<=16. This removes18 and leaves13/H23(5)=1/fifth24=8.

## Source structure and scope

Nine complete private declarations are copied with exact hashes: seven from reviewed5ee67 and two from reviewed99c7. Nine new scalar lemmas and one original-caps adapter are added. The only imported research theorems are cc2d actual24, repaired7784 actual20..22, and reviewed5ee67 actual24 fourth bound. The 99c7 source is used only for self-contained private helper credit; this module does not import its theorem or the fourth12 chain.

The proof projects actual24 at depths4/5, actual23 at depths3/4/5, and one actual22 depth5 edge whose three coordinates stay linked to the same inlet. ActualH23 recurrences at2/3/4 connect the adjacent crops. No finite census, solver, compiler, replay, native constructor evaluation, cache/ledger mutation or ref action was performed. Original working argument19db048ce4f42042c8b1b6bb725c59c6a3bf6a7f remains retained.

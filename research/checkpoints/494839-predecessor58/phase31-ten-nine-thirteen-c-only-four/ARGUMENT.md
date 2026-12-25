# History C: the original25 fifth-nine arm

Status: complete source; independent source review pending; uncompiled and unreplayed.

## Original premises

Use original caps at each independent b in {0,80,160}, with actual31.take5=[8,10,10,9,13] and actual27.take5=[14,13,6,8,16]. The exclusion adds actual25.take5=[8,12,10,3,9]. The previous CTenOnly theorem selects the same actual26.take5=[17,5,1,7,18] and actual H25(5)=0. It supplies no fixed H26(5), and none is added here.

## Actual24 lower bound

The exact public TenThreeEarlier theorem applied to actual25.take4 gives actual24.take5=[14,3,18,1,2]. Put x=actual24 sixth and c=H24(6). The moving depth6 edge gives
x%10+(2+(x+c)/10)%10=9.
With x<=18 and c<=1, x is7 or16. At width6 the actual24 scalar tail is8/14/2 at the three independent offsets, incompatible with both possibilities. Thus width>=7 follows internally in this excluded arm.

Put y=actual24 seventh and d=H24(7). The SAME moving depth7 edge emits actual25 sixth v:
v=(y+x/10)%10+(x+(y+d)/10)%10.
For x7 the high summand is7 or8; for x16 it is6 or7. Hence v>=6.

## Actual25/26/27 upper bound

The exact original C fifth history supplies H27(5)=0, so actual27 sixth u satisfies u<=9. Put r=actual26 sixth and c26=H26(6). Its actual stationary depth6 edge is
(r+1)%10+(18+(r+c26)/10)%10=u.
The bounded quotient cases leave r=0 or9; no value of H26(5) is assumed.

The actual H25(5)=0 recurrence gives (v+H25(6))/10=0. Its SAME stationary depth6 edge has low carry0 after original fifth9:
v%10+(v+H25(6))%10=r.
Both remainders are unwrapped by the actual zero quotient, and r0/9 implies v<=4. This contradicts v>=6. The valid v9/carry0 crossing emits18 and is excluded only through the actual26/27 target restriction.

## Remaining history

The second endpoint preserves the first prior C tuple unchanged: common H25(4)=0 and H26(3)=0, actual25[8,12,10,3,4]/H25(3)=0/H25(5)=1, actual26[17,5,1,7,9]/H26(4)=0/H26(5)=0.

All cuts, coordinates and carries belong to the same original rows. Six complete structural declarations are byte-exact copies of2480; four new scalar lemmas and one actual adapter are present. No whole-C or global P196 result is claimed by this module. Compiler, replay, endpoint audit, solver, census, archive, cache, ledger and ref actions: zero.

# Original A3 R5 seventh-four phase36 cut

Status: SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_UNCOMPILED_UNREPLAYED

## Public scope

Original caps, b0/80/160, actual31.take5=[8,10,10,9,13], actual27.take5=[14,13,6,4,6], actual25.take5=[8,12,10,5,11], actual23 seventh5, 和 actual27 seventh4 imply only actual36 fifth!=15. This is not a complete R5 or A3 exclusion.

The reviewed d6fb history supplies width>=10 和 actual30 sixth18. The exact b711 APIs supply actual30.take5=[15,4,6,3,9] 和 H31(5)=0. The public endpoint adds no carry or width premise. Its private actual-row adapter uses the derived width>=7.

## Correct original30 port

Stationary30 has clock1. Its sixth output is18%10+(9+(18+H30(6))/10)%10=8. Thus actual31 sixth=8. The previously rejected clock0 equation is not used.

At depth7, the source30 low carry is1 和 the preceding high summand is(18+H30(6))%10, hence8 or9. The actual recurrence H30(6)=(Q30[6]+H30(7))/10 links the depths. Therefore V=Q31[6]>=8.

## Actual forward/backward linkage

H31(5)=0 fixes Q32.take5=[18,1,2,0,7]. Actual31 sixth8 gives paired(H31(6),X=Q32[5])=(0,17) or(1,18).

Moving32 depth6-to5 gives Y=Q33[4]=15 or16 paired with X17 or18. Its recurrence fixes H32(5)=1 和 Q33.take4=[10,3,2,7].

Stationary33 gives Z=Q34[4] in{10,11,12,13}, H33(4)=1, 和 Q34.take4=[1,7,4,15].

Stationary34 clock1 gives T=Q35[4] in{7,8,9,10}, H34(4)=1, 和 Q35.take4=[6,8,11,10].

If Q36[4]=15, stationary35 gives(T+1)%10+(T+H35(5))%10=15. It forces T7/H35(5)0, then Z10, Y15/H33(5)0, X17/H31(6)0.

## Seventh contradiction

Let W=Q32[6] 和 F=Q33[5]. ActualH33(5)=0 gives(F+H33(6))/10=0, hence F<=9 without choosing H33(6).

Moving32 depth7-to6 gives(W+1)%10+(17+(W+H32(7))/10)%10=F. The actual W<=18, H32(7)<=1, F<=9 imply W<=10; valid ninth-coefficient crossings remain.

ActualH31(6)=0 gives(V+H31(7))/10=0. Stationary31 depth7 gives V%10+(V+H31(7))%10=W. Thus W=2V+H31(7), so V<=5, contradicting V>=8.

## Provenance

20 complete declarations:6 exact d6fb private copies,12 new pure scalar lemmas,1 complete actual30--36 adapter,1 public wrapper. Five direct imports 和 three called research APIs are pinned. Original manual argument is preserved. No solver, census, compiler, replay, archive, object-key, cache, ledger or ref action occurred; independent review 和 native verification remain pending.

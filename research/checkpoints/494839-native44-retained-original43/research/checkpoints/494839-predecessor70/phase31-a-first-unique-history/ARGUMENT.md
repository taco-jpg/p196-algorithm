# Original A1 unique earlier history

Status: complete Lean source; independent source review pending; uncompiled 和 unreplayed.

## Original statement 和 notation

For each independent b in {0,80,160}, write Q_s for the original row at b+s, a_s(i)=Q_s.getD i 0, 和 H_s(k)=highCarry (b+s) Q_s k. The public theorem assumes only original caps, the independent offset, Q31.take5=[8,10,10,9,13], Q27.take5=[14,13,6,4,6], 和 Q25.take5=[8,12,10,1,1].

The conclusion keeps the original rows: width>=8, H23(5)=1, Q23.take7=[16,11,8,10,9,10,9], H23(6)=H23(7)=0, Q24.take7=[14,3,18,1,0,1,9], H24(7)=1, H25(6)=H26(5)=0, 和 the paired coordinates (a25(5),a26(5),a27(5),H27(6),a28(5),a29(4))=(11,2,5,0,10,4). H26(6) is unspecified. This is a necessary history, not a whole-A1 exclusion.

## Reused original-row statements

The reviewed AFirstEarlier theorem supplies three paired original23/24 seven-prefix histories. Its first profile has Q23=[16,11,8,10,9,10,9], H23(6)=H23(7)=0, Q24=[14,3,18,1,0,1,9], 和 either sixth25=10/H24(7)=0 or sixth25=11/H24(7)=1. Its other two profiles have seventh24=18, sixth24 respectively1/10, 和 sixth25=10. Their actual H24(7) remains unspecified.

The reviewed ALowSixth theorem supplies H25(6)=H26(5)=0 和 two exact forward tuples: (sixth25,sixth26,sixth27,H27(6),sixth28,fifth29)=(10,0,3,0,6,9) or (11,2,5,0,10,4). The proof uses these public conclusions without recreating their earlier reductions.

The proof-only corrected original31 history module b711 supplies H29(5)=0 from the same original h31. Its public statement is unchanged from2fb; the used projection is result.2.2.2.2. The metadata binds the exact29bd correction map 和 independent8d4e delta review, without asserting native acceptance.

## Width8 from the actual scalar tail

The earlier profiles give seventh23 in {9,8,18}. They already give width>=7. If width=7, the accepted scalar-tail theorem identifies seventh23 with scalar(b+23), which is4,16,10 at the three independent offsets. Each conflicts with the profile domain. Thus width>=8 follows internally before any depth8 crop is used.

## First sixth10 alternative: seventh24=9

Under the first earlier profile 和 sixth25=10, the paired public conclusion fixes H24(7)=0. Let X=a23(7), c=H23(8), U=a24(7), 和 W=a25(6). The original stationary23 depth8 edge gives

    (X+1)%10 + (X+c)%10 = U,    (X+c)/10 = H23(7) = 0.

The first expression is positive for all actual bounded X,c. The ninth crossing X=9,c=0 produces U=9 和 remains in the proof. Hence U>=1.

The original moving24 depth8 edge gives

    U%10 + (9+(U+H24(8))/10)%10 = W.

Its quotient is actual H24(7)=0, so W=U+9. Original H25(6)=0 和 the high-carry recurrence force W<=9. Consequently U=0, contradicting U>=1. Both depth8 inlets are actual carries; none is selected freely.

## Other sixth10 alternatives: seventh24=18

The paired original24 prefix is [14,3,18,1,0,S,18] with S=1 or10. Its actual low carry before the eighth coordinate is (18+S/10)/10=1. The moving24 depth8 edge is therefore

    (U+1)%10 + (18+(U+H24(8))/10)%10 = W.

The high summand is8 or9; it follows that W>=8. Again H25(6)=0 gives W<=9, so W=8 or9.

The original stationary25 depth6 edge, with the actual H25(6)=0, fixes Q26.take6=[17,5,1,3,3,0]. The original stationary25 depth7 edge then gives seventh26 V in {9,17,18} from

    (W+1)%10 + (W+H25(7))%10 = V,
    (W+H25(7))/10 = H25(6)=0.

The actual26 depth7 coordinate retains its literal zero addend:

    V%10 + (0+(V+H26(7))/10)%10 = Z,

where Z is seventh27. This exact raw form prevents the previously diagnosed definitional-normalization error. H27(6)=0 comes from the same forward sixth10 tuple; its recurrence bounds Z<=9, leaving Z=8 or9.

The actual27 depth6 edge with H27(6)=0 fixes Q28.take6=[9,7,13,8,12,6]. The actual27 depth7 equation Z%10+(Z+H27(7))%10=G, together with actual H27(6)=0, yields seventh28 G in {16,17,18}.

Finally the original moving28 depth7 edge yields the actual29 sixth coordinate Y:

    G%10 + (6+(G+H28(7))/10)%10 = Y.

All surviving G values give Y>=13. The independent original31 public history supplies H29(5)=0; its actual recurrence H29(5)=(Y+H29(6))/10 forces Y<10. This contradiction excludes both seventh24=18 profiles.

## Public composition 和 accounting

Every sixth25=10 possibility is now contradictory. The existing forward tuple selects sixth25=11. The existing three-profile predecessor theorem then selects only its first earlier profile 和 the paired actual H24(7)=1. No new predecessor premise is introduced.

Seven complete structural helper declarations are exact copies from131e3. Seven scalar lemmas, two private original-row adapters, 和 one public composition are new. All seven direct imports 和 each helper identity are pinned separately. The earlier symbolic argument77a2 is preserved as history.

No compiler, checker, endpoint audit, census, solver, archive operation, cache installation, ledger write, or ref mutation was performed for this packet. Source completeness 和 exact remote readback do not imply native verification or acceptance.

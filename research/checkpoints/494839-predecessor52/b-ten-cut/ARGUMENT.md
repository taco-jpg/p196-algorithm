# Original X10 shared-history obstruction

Status: complete Lean source; compilation, official replay and axiom audit pending.

The source retains the SAME actual rows at every adjacent edge. Let Qj denote row(b+j), with b independently0,80,160, and Hj(k) its actual suffix carry after k coefficients.

## Earlier history

Assume Q43.take4=[11,12,14,10]. Original42's coordinate equations put its second in{8,17} and third in{6,15}. The SAME41 predecessor has second4 or8. The moving40 head equation forces Q40[1]=0. Terminal40ZeroThird then gives Q40[2]<=7, excluding the41second8/42second17 option. The independent Terminal42EightSixCut excludes42[4,8,6]. Thus Q42 begins[4,8,15] and Q41 begins[2,4,7], with H41(3)=1.

The42fourth is4 or13. The41fourth is correspondingly12 or16; every matching moving40 five-prefix gives the41fourth at most13. Hence Q42.take4=[4,8,15,4], Q41.take4=[2,4,7,12], and H41(4)=0.

Moving40 now permits (Q40[3],Q40[4])=(3,9),(3,18), or(12,18). The last option forces, along the SAME39 edge, Q39.take5=[10,9,11,15,18]. Its SAME38 predecessor has second3 or12, third8 or17, fourth7 or16. The original38 fifth-output formula is a decimal digit plus (fourth38+H38(4)) mod10, hence at most17. This contradicts the required39fifth18. Therefore Q40.take4=[2,0,4,3], Q40[4] is9 or18, and the9 case has H40(5)=0.

## Fifth contradiction

For width>=6, write y=Q40[4],v=Q40[5],c=H40(6). The SAME moving40 edge gives

    Q41[4]=(v+y/10)%10+(y+(v+c)/10)%10.

If y=9, the retained actual carry equation gives (v+c)/10=0, so Q41[4]>=9. If y=18, the binary actual carry makes the high digit8 or9, so Q41[4]>=8.

Conversely let a=Q41[4],c1=H41(5),s=Q42[4],c2=H42(5),w=Q43[4]. The SAME41/42 edges give

    (a+c1)/10=0
    s=(a+1)%10+(a+c1)%10
    w=s%10+(4+(s+c2)/10)%10.

If w is9 or11, these equations imply a<=7 (the exact possibilities are2,3,6,7). This contradicts the preceding lower bound8. Both B fifths are therefore excluded under the stated width premise.

No source-row equality across laps, selected free carry, low-exit weakening, new tail induction, constructor run, or transition census occurs. The actual-cap adapters use the unchanged caps_window_partial_edge and actual high_carry_step identities. The new earlier inequality and generic42 exclusion remain pinned source dependencies until their canonical gates pass.

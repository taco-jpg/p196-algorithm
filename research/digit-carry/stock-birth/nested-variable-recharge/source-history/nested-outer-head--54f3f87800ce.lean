import NestedZeroGluing
namespace Fusion196.NestedOuterHead
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily Fusion196.NestedZeroGluing
open Fusion196.MultiwallRecharge (Phase check check_sound)
open Fusion196.MultiwallCutMacro (segment state labels qAt)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def phases:List Phase:=[⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<9999999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBBBBB",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWWWWWWW",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A454729999999999999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBBBBBB",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::::::::::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNNNNNN",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>59999999999999999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBBBBBBB",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D:::::::::::::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNNNNNNN",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<99999999999999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBBBBBBB",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDDDDDDDDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNNNNN",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B49999999999999999>02?A?;0=<39;?769918?2@1=9B;;933@B;A:>980229A7<5=;>8BBBBBBBBBB",none,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?::::::::::::::::H0=TVTE;RF>:PI76991CI=J<RNWPEM3>UWPVOHM802=:KBF@RPHCWWWWWWWWWW",1⟩,
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>9999999999999994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBBBBBB",none,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDDDDDDDDDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNNNNNN",0⟩,
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>899999999999999999:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBBBBBBBB",none,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D::::::::::::::::::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNNNNNNNN",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B999999999999999990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBBBBBBB",none,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDDDDDDDDDDDDDDDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNNNNNN",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@9999999999999999921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBBBBBBB",none,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMMMMMMMMMMMMMMMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWWWWWWW",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???69999999999999999<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBB",none,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND:::::::::::::::::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNNN",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>99999999999999994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBB",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDDDDDDDDDDDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNNNN",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:664999999999999999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBBB",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00:::::::::::::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNN",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<9999999999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBB",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWWWW",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A454729999999999999999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBBB",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::::::::::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNNN",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>59999999999999999999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBBBB",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D::::::::::::::::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNNNN",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<99999999999999999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBBBB",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDDDDDDDDDDDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNN",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B49999999999999999999>02?A?;0=<39;?769918?2@1=9B;;933@B;A:>980229A7<5=;>8BBBBBBB",none,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?:::::::::::::::::::H0=TVTE;RF>:PI76991CI=J<RNWPEM3>UWPVOHM802=:KBF@RPHCWWWWWWW",1⟩,
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>9999999999999999994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBBB",none,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDDDDDDDDDDDDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNNN",0⟩,
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>899999999999999999999:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBBBBB",none,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D:::::::::::::::::::::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNNNNN",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B999999999999999999990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBBBB",none,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDDDDDDDDDDDDDDDDDDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNNN",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@9999999999999999999921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBBBB",none,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMMMMMMMMMMMMMMMMMMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWWWW",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???69999999999999999999<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBB",none,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND::::::::::::::::::::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNN",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>99999999999999999994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBB",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDDDDDDDDDDDDDDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNN",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:664999999999999999999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBB",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::::::::::::::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNN",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<9999999999999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBB",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWW",1⟩]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def H (t u v:Nat):List Nat:=
  segment (phase t) 0 54++List.replicate u (qAt (phase t) 54)++
  segment (phase t) 54 126++List.replicate v (qAt (phase t) 126)++
  segment (phase t) 126 130
def V (t:Nat):Prop:=
  let p:=phase t
  let q:=phase (t+1)
  check (initial p.g) (state p 54) (segment p 0 54) (segment q 0 54) (labels p 0 54)=true ∧
  check (state p 54) (state p 54) [qAt p 54] [qAt q 54] [state p 54]=true ∧
  check (state p 54) (state p 126) (segment p 54 126) (segment q 54 126) (labels p 54 126)=true ∧
  check (state p 126) (state p 126) [qAt p 126] [qAt q 126] [state p 126]=true ∧
  check (state p 126) (hiPort p.g) (segment p 126 130) (segment q 126 130) (labels p 126 130)=true
instance (t:Nat):Decidable (V t):=by unfold V;infer_instance
theorem walk_repeat {p:State}{x y:Nat}(h:Walk p p [x] [y])(n:Nat):
    Walk p p (List.replicate n x) (List.replicate n y):=by
  induction n with
  |zero=>exact Walk.nil p
  |succ n ih=>exact appendWalk h ih
theorem walk (t u v:Nat)(h:V t):Walk (initial (phase t).g) (hiPort (phase t).g) (H t u v) (H (t+1) u v):=by
  obtain ⟨a,b,c,d,e⟩:=h
  unfold H
  exact appendWalk (appendWalk (appendWalk (appendWalk (check_sound _ _ _ _ _ a)
    (walk_repeat (check_sound _ _ _ _ _ b) u)) (check_sound _ _ _ _ _ c))
    (walk_repeat (check_sound _ _ _ _ _ d) v)) (check_sound _ _ _ _ _ e)
theorem v0:V 0:=by decide +kernel
theorem v1:V 1:=by decide +kernel
theorem v2:V 2:=by decide +kernel
theorem v3:V 3:=by decide +kernel
theorem v4:V 4:=by decide +kernel
theorem v5:V 5:=by decide +kernel
theorem v6:V 6:=by decide +kernel
theorem v7:V 7:=by decide +kernel
theorem v8:V 8:=by decide +kernel
theorem v9:V 9:=by decide +kernel
theorem v10:V 10:=by decide +kernel
theorem v11:V 11:=by decide +kernel
theorem v12:V 12:=by decide +kernel
theorem v13:V 13:=by decide +kernel
theorem v14:V 14:=by decide +kernel
theorem v15:V 15:=by decide +kernel
theorem v16:V 16:=by decide +kernel
theorem v17:V 17:=by decide +kernel
theorem v18:V 18:=by decide +kernel
theorem v19:V 19:=by decide +kernel
theorem v20:V 20:=by decide +kernel
theorem v21:V 21:=by decide +kernel
theorem v22:V 22:=by decide +kernel
theorem v23:V 23:=by decide +kernel

theorem entry (u v:Nat):HeadPath [0,0,0,1,0,0,0] (H 5 u v) (H 12 u v):=by
  apply HeadPath.cons (by decide) (walk 5 u v v5)
  apply HeadPath.cons (by decide) (walk 6 u v v6)
  apply HeadPath.cons (by decide) (walk 7 u v v7)
  apply HeadPath.cons (by decide) (walk 8 u v v8)
  apply HeadPath.cons (by decide) (walk 9 u v v9)
  apply HeadPath.cons (by decide) (walk 10 u v v10)
  apply HeadPath.cons (by decide) (walk 11 u v v11)
  exact HeadPath.nil _
theorem lap (u v:Nat):HeadPath (calendar (fun t=>if t%4=0 then 1 else 0) 0 24) (H 0 u v) (H 24 u v):=by
  apply HeadPath.cons (by decide) (walk 0 u v v0)
  apply HeadPath.cons (by decide) (walk 1 u v v1)
  apply HeadPath.cons (by decide) (walk 2 u v v2)
  apply HeadPath.cons (by decide) (walk 3 u v v3)
  apply HeadPath.cons (by decide) (walk 4 u v v4)
  apply HeadPath.cons (by decide) (walk 5 u v v5)
  apply HeadPath.cons (by decide) (walk 6 u v v6)
  apply HeadPath.cons (by decide) (walk 7 u v v7)
  apply HeadPath.cons (by decide) (walk 8 u v v8)
  apply HeadPath.cons (by decide) (walk 9 u v v9)
  apply HeadPath.cons (by decide) (walk 10 u v v10)
  apply HeadPath.cons (by decide) (walk 11 u v v11)
  apply HeadPath.cons (by decide) (walk 12 u v v12)
  apply HeadPath.cons (by decide) (walk 13 u v v13)
  apply HeadPath.cons (by decide) (walk 14 u v v14)
  apply HeadPath.cons (by decide) (walk 15 u v v15)
  apply HeadPath.cons (by decide) (walk 16 u v v16)
  apply HeadPath.cons (by decide) (walk 17 u v v17)
  apply HeadPath.cons (by decide) (walk 18 u v v18)
  apply HeadPath.cons (by decide) (walk 19 u v v19)
  apply HeadPath.cons (by decide) (walk 20 u v v20)
  apply HeadPath.cons (by decide) (walk 21 u v v21)
  apply HeadPath.cons (by decide) (walk 22 u v v22)
  apply HeadPath.cons (by decide) (walk 23 u v v23)
  exact HeadPath.nil _
theorem lastpart (u v:Nat):HeadPath (calendar (fun t=>if t%4=0 then 1 else 0) 0 19) (H 0 u v) (H 19 u v):=by
  apply HeadPath.cons (by decide) (walk 0 u v v0)
  apply HeadPath.cons (by decide) (walk 1 u v v1)
  apply HeadPath.cons (by decide) (walk 2 u v v2)
  apply HeadPath.cons (by decide) (walk 3 u v v3)
  apply HeadPath.cons (by decide) (walk 4 u v v4)
  apply HeadPath.cons (by decide) (walk 5 u v v5)
  apply HeadPath.cons (by decide) (walk 6 u v v6)
  apply HeadPath.cons (by decide) (walk 7 u v v7)
  apply HeadPath.cons (by decide) (walk 8 u v v8)
  apply HeadPath.cons (by decide) (walk 9 u v v9)
  apply HeadPath.cons (by decide) (walk 10 u v v10)
  apply HeadPath.cons (by decide) (walk 11 u v v11)
  apply HeadPath.cons (by decide) (walk 12 u v v12)
  apply HeadPath.cons (by decide) (walk 13 u v v13)
  apply HeadPath.cons (by decide) (walk 14 u v v14)
  apply HeadPath.cons (by decide) (walk 15 u v v15)
  apply HeadPath.cons (by decide) (walk 16 u v v16)
  apply HeadPath.cons (by decide) (walk 17 u v v17)
  apply HeadPath.cons (by decide) (walk 18 u v v18)
  exact HeadPath.nil _
theorem repJoin (a b x:Nat)(s:List Nat):List.replicate a x++(List.replicate b x++s)=List.replicate (a+b) x++s:=by rw [←List.append_assoc,List.replicate_append_replicate]
def A0:List Nat:=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12]
def W0:List Nat:=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
theorem shape0 (u v:Nat):H 0 u v=A0++List.replicate (u+17) 9++W0++List.replicate (v+11) 18:=by
  change (A0++List.replicate 3 9)++List.replicate u 9++(List.replicate 14 9++W0++List.replicate 7 18)++List.replicate v 18++List.replicate 4 18=_
  simp only [List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 3+u+14=u+17 by omega,show 7+v+4=v+11 by omega]
def A5:List Nat:=[1,5,11,12,9,10,8,3,11,6,14,16,10,0,14,12,9,8,7,2,8,12,5,17,14,7,9,14,13,10,9,10,4,9,8,0,3,5,5,10,17,5,12,11,14,16,10,4,4,10,16,13,14]
def W5:List Nat:=[4,5,2,8,14,14,8,2,4,7,6,13,1,8,13,13,15,18,10,9,14,8,9,8,5,4,9,11,4,1,13,6,10,16,11,10,9,6,4,18,8,2,4,12,7,15,10,8,9,6,7,13,17]
theorem shape5 (u v:Nat):H 5 u v=A5++List.replicate (u+15) 9++W5++List.replicate (v+9) 18:=by
  change (A5++List.replicate 1 9)++List.replicate u 9++(List.replicate 14 9++W5++List.replicate 5 18)++List.replicate v 18++List.replicate 4 18=_
  simp only [List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 1+u+14=u+15 by omega,show 5+v+4=v+9 by omega]
def A12:List Nat:=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12]
def W12:List Nat:=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
theorem shape12 (u v:Nat):H 12 u v=A12++List.replicate (u+20) 9++W12++List.replicate (v+8) 18:=by
  change (A12++List.replicate 3 9)++List.replicate u 9++(List.replicate 17 9++W12++List.replicate 4 18)++List.replicate v 18++List.replicate 4 18=_
  simp only [List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 3+u+17=u+20 by omega,show 4+v+4=v+8 by omega]
def A19:List Nat:=[5,2,7,12,0,3,14,15,5,9,0,9,3,4,18,11,9,15,9,10,14,10,5,12,0,13,9,9,17,4,0,3,9,17,13,1,13,1,3,4,11,5,11,9,1,9,3,18,18,3,8,18]
def W19:List Nat:=[0,10,15,0,0,15,9,17,9,7,13,7,14,15,17,5,17,5,1,9,15,18,14,1,9,9,5,18,6,13,8,4,8,9,3,9,7,0,14,15,9,18,9,13,3,4,15,18,6,11,16,13]
theorem shape19 (u v:Nat):H 19 u v=A19++List.replicate (u+20) 9++W19++List.replicate (v+6) 18:=by
  change (A19++List.replicate 2 9)++List.replicate u 9++(List.replicate 18 9++W19++List.replicate 2 18)++List.replicate v 18++List.replicate 4 18=_
  simp only [List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 2+u+18=u+20 by omega,show 2+v+4=v+6 by omega]
def A24:List Nat:=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12]
def W24:List Nat:=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
theorem shape24 (u v:Nat):H 24 u v=A24++List.replicate (u+23) 9++W24++List.replicate (v+5) 18:=by
  change (A24++List.replicate 3 9)++List.replicate u 9++(List.replicate 20 9++W24++List.replicate 1 18)++List.replicate v 18++List.replicate 4 18=_
  simp only [List.append_assoc,repJoin,List.replicate_append_replicate]
  rw [show 3+u+20=u+23 by omega,show 1+v+4=v+5 by omega]
theorem entry_reset (u v:Nat):H 12 u (v+3)=H 0 (u+3) v:=by
  rw [shape12,shape0]
  rw [show A12=A0 by decide +kernel, show W12=W0 by decide +kernel]
theorem lap_reset (u v:Nat):H 24 u (v+6)=H 0 (u+6) v:=by
  rw [shape24,shape0]
  rw [show A24=A0 by decide +kernel, show W24=W0 by decide +kernel]
#print axioms entry
#print axioms lap
#print axioms lastpart
#print axioms entry_reset
#print axioms lap_reset
end Fusion196.NestedOuterHead

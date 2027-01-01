import MultiwallCutMacro
import NeutralSwitchNumeric

namespace Fusion196.P53GrowthBranchCycle
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase vals decode check check_sound)
open Fusion196.MultiwallCutMacro
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def phases : List Phase := [
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<9999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBBBBBBBBBBBBBBB",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWWWWWWWWWWWWWWWWW",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A454729999999999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBBBBBBBBBBBBBBBB",some 18,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNNNNNNNNNNNNNNNN",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>59999999999999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBBBBBBBBBBBBBBBBB",some 18,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D::::::::::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNNNNNNNNNNNNNNNNN",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<99999999999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBBBBBBBBBBBBBBBBB",some 18,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDDDDDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNNNNNNNNNNNNNNN",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B49999999999999>02?A?;0=<39;?769918?2@1=9B;;933@B;A:>980229A7<5=;>8BBBBBBBBBBBBBBBBBBBB",some 18,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?:::::::::::::H0=TVTE;RF>:PI76991CI=J<RNWPEM3>UWPVOHM802=:KBF@RPHCWWWWWWWWWWWWWWWWWWWW",1⟩,
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>9999999999994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBBBBBBBBBBBBBBBBB",none,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDDDDDDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNNNNNNNNNNNNNNNNN",0⟩,
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>899999999999999:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBBBBBBBBBBBBBBBBBBB",none,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D:::::::::::::::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNNNNNNNNNNNNNNNNNNN",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B999999999999990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBBBBBBBBBBBBBBBBBB",none,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDDDDDDDDDDDDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNNNNNNNNNNNNNNNNN",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@9999999999999921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBBBBBBBBBBBBBBBBBB",none,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMMMMMMMMMMMMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWWWWWWWWWWWWWWWWWW",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???69999999999999<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBBBBBBBBBBBBB",some 18,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND::::::::::::::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNNNNNNNNNNNNNN",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>99999999999994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBBBBBBBBBBBBB",some 18,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDDDDDDDDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNNNNNNNNNNNNNNN",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:664999999999999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBBBBBBBBBBBBBB",some 18,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::::::::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNNNNNNNNNNNN",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<9999999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBBBBBBBBBBBBB",some 18,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWWWWWWWWWWWWWWW",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A454729999999999999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBBBBBBBBBBBBBBB",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::::::::::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNNNNNNNNNNNNNNN",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>59999999999999999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBBBBBBBBBBBBBBBB",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D:::::::::::::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNNNNNNNNNNNNNNNN",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<99999999999999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBBBBBBBBBBBBBBBB",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDDDDDDDDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNNNNNNNNNNNNNN",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B49999999999999999>02?A?;0=<39;?769918?2@1=9B;;933@B;A:>980229A7<5=;>8BBBBBBBBBBBBBBBBBBB",none,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?::::::::::::::::H0=TVTE;RF>:PI76991CI=J<RNWPEM3>UWPVOHM802=:KBF@RPHCWWWWWWWWWWWWWWWWWWW",1⟩,
⟨"15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>9999999999999994528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=ABBBBBBBBBBBBBBBBBB",some 18,"00:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDDDDDDDDDDDDDD000:ND0000:D0:NNNNNND0000::D0:D:NNNDD0:D00:D:ND000:NNNNNNNNNNNNNNNNNNNN",0⟩,
⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>899999999999999999:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBBBBBBBBBBBBBBBBB",some 18,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D::::::::::::::::::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNNNNNNNNNNNNNNNNN",0⟩,
⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B999999999999999990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBBBBBBBBBBBBBBBBB",some 18,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDDDDDDDDDDDDDDDDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNNNNNNNNNNNNNNN",0⟩,
⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@9999999999999999921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBBBBBBBBBBBBBBBBB",some 18,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMMMMMMMMMMMMMMMMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWWWWWWWWWWWWWWWWW",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???69999999999999999<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBBBBBBBBBBBB",none,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND:::::::::::::::::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNNNNNNNNNNNNN",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>99999999999999994766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBBBBBBBBBBBB",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDDDDDDDDDDDDDDDDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNNNNNNNNNNNNNN",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:664999999999999999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBBBBBBBBBBBBB",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00:::::::::::::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNNNNNNNNNNN",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<9999999999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBBBBBBBBBBBB",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWWWWWWWWWWWWWW",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A454729999999999999999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBBBBBBBBBBBBB",some 18,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::::::::::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNNNNNNNNNNNNN",0⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def i0 : Nat := 58
def i1 : Nat := 130
def cuts : List Nat := [i0,i1]
def param (u v i : Nat) : Nat := if i=i0 then u else if i=i1 then v else 0
def row (t u v : Nat) : Word := word (phase t) (param u v) cuts

theorem valid_0 : Valid (phase 0) (phase 1) cuts := by decide +kernel
theorem step_0 (u v : Nat) : CompleteStep (row 0 u v) (row 1 u v) :=
  step_of_valid _ _ _ _ valid_0
theorem valid_1 : Valid (phase 1) (phase 2) cuts := by decide +kernel
theorem step_1 (u v : Nat) : CompleteStep (row 1 u v) (row 2 u v) :=
  step_of_valid _ _ _ _ valid_1
theorem valid_2 : Valid (phase 2) (phase 3) cuts := by decide +kernel
theorem step_2 (u v : Nat) : CompleteStep (row 2 u v) (row 3 u v) :=
  step_of_valid _ _ _ _ valid_2
theorem valid_3 : Valid (phase 3) (phase 4) cuts := by decide +kernel
theorem step_3 (u v : Nat) : CompleteStep (row 3 u v) (row 4 u v) :=
  step_of_valid _ _ _ _ valid_3
theorem valid_4 : Valid (phase 4) (phase 5) cuts := by decide +kernel
theorem step_4 (u v : Nat) : CompleteStep (row 4 u v) (row 5 u v) :=
  step_of_valid _ _ _ _ valid_4
theorem valid_5 : Valid (phase 5) (phase 6) cuts := by decide +kernel
theorem step_5 (u v : Nat) : CompleteStep (row 5 u v) (row 6 u v) :=
  step_of_valid _ _ _ _ valid_5
theorem valid_6 : Valid (phase 6) (phase 7) cuts := by decide +kernel
theorem step_6 (u v : Nat) : CompleteStep (row 6 u v) (row 7 u v) :=
  step_of_valid _ _ _ _ valid_6
theorem valid_7 : Valid (phase 7) (phase 8) cuts := by decide +kernel
theorem step_7 (u v : Nat) : CompleteStep (row 7 u v) (row 8 u v) :=
  step_of_valid _ _ _ _ valid_7
theorem valid_8 : Valid (phase 8) (phase 9) cuts := by decide +kernel
theorem step_8 (u v : Nat) : CompleteStep (row 8 u v) (row 9 u v) :=
  step_of_valid _ _ _ _ valid_8
theorem valid_9 : Valid (phase 9) (phase 10) cuts := by decide +kernel
theorem step_9 (u v : Nat) : CompleteStep (row 9 u v) (row 10 u v) :=
  step_of_valid _ _ _ _ valid_9
theorem valid_10 : Valid (phase 10) (phase 11) cuts := by decide +kernel
theorem step_10 (u v : Nat) : CompleteStep (row 10 u v) (row 11 u v) :=
  step_of_valid _ _ _ _ valid_10
theorem valid_11 : Valid (phase 11) (phase 12) cuts := by decide +kernel
theorem step_11 (u v : Nat) : CompleteStep (row 11 u v) (row 12 u v) :=
  step_of_valid _ _ _ _ valid_11
theorem valid_12 : Valid (phase 12) (phase 13) cuts := by decide +kernel
theorem step_12 (u v : Nat) : CompleteStep (row 12 u v) (row 13 u v) :=
  step_of_valid _ _ _ _ valid_12
theorem valid_13 : Valid (phase 13) (phase 14) cuts := by decide +kernel
theorem step_13 (u v : Nat) : CompleteStep (row 13 u v) (row 14 u v) :=
  step_of_valid _ _ _ _ valid_13
theorem valid_14 : Valid (phase 14) (phase 15) cuts := by decide +kernel
theorem step_14 (u v : Nat) : CompleteStep (row 14 u v) (row 15 u v) :=
  step_of_valid _ _ _ _ valid_14
theorem valid_15 : Valid (phase 15) (phase 16) cuts := by decide +kernel
theorem step_15 (u v : Nat) : CompleteStep (row 15 u v) (row 16 u v) :=
  step_of_valid _ _ _ _ valid_15
theorem valid_16 : Valid (phase 16) (phase 17) cuts := by decide +kernel
theorem step_16 (u v : Nat) : CompleteStep (row 16 u v) (row 17 u v) :=
  step_of_valid _ _ _ _ valid_16
theorem valid_17 : Valid (phase 17) (phase 18) cuts := by decide +kernel
theorem step_17 (u v : Nat) : CompleteStep (row 17 u v) (row 18 u v) :=
  step_of_valid _ _ _ _ valid_17
theorem valid_18 : Valid (phase 18) (phase 19) cuts := by decide +kernel
theorem step_18 (u v : Nat) : CompleteStep (row 18 u v) (row 19 u v) :=
  step_of_valid _ _ _ _ valid_18
theorem valid_19 : Valid (phase 19) (phase 20) cuts := by decide +kernel
theorem step_19 (u v : Nat) : CompleteStep (row 19 u v) (row 20 u v) :=
  step_of_valid _ _ _ _ valid_19
theorem valid_20 : Valid (phase 20) (phase 21) cuts := by decide +kernel
theorem step_20 (u v : Nat) : CompleteStep (row 20 u v) (row 21 u v) :=
  step_of_valid _ _ _ _ valid_20
theorem valid_21 : Valid (phase 21) (phase 22) cuts := by decide +kernel
theorem step_21 (u v : Nat) : CompleteStep (row 21 u v) (row 22 u v) :=
  step_of_valid _ _ _ _ valid_21
theorem valid_22 : Valid (phase 22) (phase 23) cuts := by decide +kernel
theorem step_22 (u v : Nat) : CompleteStep (row 22 u v) (row 23 u v) :=
  step_of_valid _ _ _ _ valid_22
theorem valid_23 : Valid (phase 23) (phase 24) cuts := by decide +kernel
theorem step_23 (u v : Nat) : CompleteStep (row 23 u v) (row 24 u v) :=
  step_of_valid _ _ _ _ valid_23
theorem valid_24 : Valid (phase 24) (phase 25) cuts := by decide +kernel
theorem step_24 (u v : Nat) : CompleteStep (row 24 u v) (row 25 u v) :=
  step_of_valid _ _ _ _ valid_24

def varWord (p : Phase) (i : Nat) (xs : List Nat) (n : Nat→Nat) (cs : List Nat) : Word :=
  ⟨segment p 0 i++xs++stretch p i n cs,p.center⟩

theorem varStep (p q : Phase) (i : Nat) (xs ys : List Nat) (n : Nat→Nat) (cs : List Nat)
    (h : Valid p q (i::cs)) (hW : Walk (state p i) (state p i) xs ys) :
    CompleteStep (varWord p i xs n cs) (varWord q i ys n cs) := by
  obtain ⟨hg,hK,hT,hC⟩:=h
  obtain ⟨hP,_,_,hR⟩:=hK
  obtain ⟨ht,hout⟩:=cut_walk p q i (state p i) n cs hR
  refine ⟨p.g,endState p,segment q 0 i++ys++outStretch p q i n cs,hg,?_,hT,?_,hC⟩
  · have hp := check_sound _ _ _ _ _ hP
    simpa only [varWord,List.append_assoc] using appendWalk hp (appendWalk hW ht)
  · unfold extra at hout
    simp only [varWord,List.append_assoc,hout]

def preTile : Bool→List Nat
  | false=>[9,9,9,9]
  | true=>[4,9,14,9]
def postTile : Bool→List Nat
  | false=>[9,9,9,9]
  | true=>[14,14,4,4]
def preTiles : List Bool→List Nat
  | []=>[]
  | b::bs=>preTile b++preTiles bs
def postTiles : List Bool→List Nat
  | []=>[]
  | b::bs=>postTile b++postTiles bs

theorem tileG (b : Bool) :
    Walk (state (phase 0) i0) (state (phase 0) i0) (preTile b) (postTile b) := by
  cases b with
  | false =>
    exact check_sound _ _ _ _ ([29,29,29,29].map (decode 1)) (by decide +kernel)
  | true =>
    exact check_sound _ _ _ _ ([15,10,24,29].map (decode 1)) (by decide +kernel)

theorem tileF (b : Bool) :
    Walk (state (phase 1) i0) (state (phase 1) i0) (postTile b) (List.replicate 4 9) := by
  cases b with
  | false =>
    exact check_sound _ _ _ _ ([10,10,10,10].map (decode 0)) (by decide +kernel)
  | true =>
    exact check_sound _ _ _ _ ([30,20,0,10].map (decode 0)) (by decide +kernel)

theorem tilesG (bs:List Bool) :
    Walk (state (phase 0) i0) (state (phase 0) i0) (preTiles bs) (postTiles bs) := by
  induction bs with
  | nil => exact Walk.nil _
  | cons b bs ih => exact appendWalk (tileG b) ih

theorem repAdd (x m n : Nat) :
    List.replicate (m+n) x=List.replicate m x++List.replicate n x := by
  induction m with
  | zero=>simp
  | succ m ih=>rw [show m+1+n=m+n+1 by omega,List.replicate_succ,ih,List.replicate_succ];rfl

theorem tilesF (bs : List Bool) :
    Walk (state (phase 1) i0) (state (phase 1) i0) (postTiles bs) (List.replicate (4*bs.length) 9) := by
  induction bs with
  | nil => exact Walk.nil _
  | cons b bs ih =>
    change Walk _ _ (postTile b++postTiles bs) (List.replicate (4*(bs.length+1)) 9)
    rw [show 4*(bs.length+1)=4+4*bs.length by omega,repAdd]
    exact appendWalk (tileF b) ih

def prev (bs:List Bool) (v:Nat):Word:=varWord (phase 0) i0 (preTiles bs) (param 0 v) [i1]
def variant (bs:List Bool) (v:Nat):Word:=varWord (phase 1) i0 (postTiles bs) (param 0 v) [i1]

theorem variant_birth (bs:List Bool) (v:Nat) : CompleteStep (prev bs v) (variant bs v) :=
  varStep _ _ _ _ _ _ _ valid_0 (tilesG bs)

theorem collapse (bs:List Bool) (v:Nat) : CompleteStep (variant bs v) (row 2 (4*bs.length) v) := by
  have h := varStep _ _ _ _ _ (param 0 v) [i1] valid_1 (tilesF bs)
  have he : varWord (phase 2) i0 (List.replicate (4*bs.length) 9) (param 0 v) [i1] =
      row 2 (4*bs.length) v := by
    have h9 : qAt (phase 2) 58=9 := by decide +kernel
    simp [varWord,row,word,stretch,param,cuts,i0,i1,h9]
  rw [he] at h
  exact h

def P1 : List Nat := [1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2,9]
def V1 : List Nat := [16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17,18]

theorem row1_normal (u v : Nat) :
    row 1 u v = ⟨P1++List.replicate (u+12) 9++V1++List.replicate (v+19) 18,some 18⟩ := by
  have hA : segment (phase 1) 0 i0=P1++List.replicate 5 9 := by decide +kernel
  have hB : segment (phase 1) i0 i1=List.replicate 7 9++V1++List.replicate 12 18 := by decide +kernel
  have hC : (raw (phase 1)).drop i1=List.replicate 7 18 := by decide +kernel
  have h9 : qAt (phase 1) i0=9 := by decide +kernel
  have h18 : qAt (phase 1) i1=18 := by decide +kernel
  have hcent : (phase 1).center=some 18 := by decide +kernel
  unfold row word
  simp only [cuts,stretch,param,if_pos rfl,show i1≠i0 by decide,if_false,if_true,hA,hB,hC,h9,h18,hcent]
  rw [show u+12=5+u+7 by omega,show v+19=12+v+7 by omega]
  simp only [repAdd,List.append_assoc]

theorem row25_normal (u v : Nat) :
    row 25 u v = ⟨P1++List.replicate (u+18) 9++V1++List.replicate (v+16) 18,some 18⟩ := by
  have hA : segment (phase 25) 0 i0=P1++List.replicate 5 9 := by decide +kernel
  have hB : segment (phase 25) i0 i1=List.replicate 13 9++V1++List.replicate 6 18 := by decide +kernel
  have hC : (raw (phase 25)).drop i1=List.replicate 10 18 := by decide +kernel
  have h9 : qAt (phase 25) i0=9 := by decide +kernel
  have h18 : qAt (phase 25) i1=18 := by decide +kernel
  have hcent : (phase 25).center=some 18 := by decide +kernel
  unfold row word
  simp only [cuts,stretch,param,if_pos rfl,show i1≠i0 by decide,if_false,if_true,hA,hB,hC,h9,h18,hcent]
  rw [show u+18=5+u+13 by omega,show v+16=6+v+10 by omega]
  simp only [repAdd,List.append_assoc]

theorem row_return (u v:Nat):row 25 u (v+3)=row 1 (u+6) v:=by
  rw [row25_normal,row1_normal]

inductive Steps : Nat→Word→Word→Prop
  | nil (a:Word):Steps 0 a a
  | cons {n:Nat}{a b c:Word}:CompleteStep a b→Steps n b c→Steps (n+1) a c

theorem phase_return (bs:List Bool) (v:Nat) :
    Steps 24 (variant bs (v+3)) (row 1 (4*bs.length+6) v) := by
  rw [←row_return]
  exact Steps.cons (collapse bs (v+3)) (Steps.cons (step_2 (4*bs.length) (v+3)) (Steps.cons (step_3 (4*bs.length) (v+3)) (Steps.cons (step_4 (4*bs.length) (v+3)) (Steps.cons (step_5 (4*bs.length) (v+3)) (Steps.cons (step_6 (4*bs.length) (v+3)) (Steps.cons (step_7 (4*bs.length) (v+3)) (Steps.cons (step_8 (4*bs.length) (v+3)) (Steps.cons (step_9 (4*bs.length) (v+3)) (Steps.cons (step_10 (4*bs.length) (v+3)) (Steps.cons (step_11 (4*bs.length) (v+3)) (Steps.cons (step_12 (4*bs.length) (v+3)) (Steps.cons (step_13 (4*bs.length) (v+3)) (Steps.cons (step_14 (4*bs.length) (v+3)) (Steps.cons (step_15 (4*bs.length) (v+3)) (Steps.cons (step_16 (4*bs.length) (v+3)) (Steps.cons (step_17 (4*bs.length) (v+3)) (Steps.cons (step_18 (4*bs.length) (v+3)) (Steps.cons (step_19 (4*bs.length) (v+3)) (Steps.cons (step_20 (4*bs.length) (v+3)) (Steps.cons (step_21 (4*bs.length) (v+3)) (Steps.cons (step_22 (4*bs.length) (v+3)) (Steps.cons (step_23 (4*bs.length) (v+3)) (Steps.cons (step_24 (4*bs.length) (v+3)) (Steps.nil _))))))))))))))))))))))))

theorem postTiles_inj {xs ys : List Bool} (h : postTiles xs=postTiles ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => cases b <;> simp [postTiles,postTile] at h
  | cons a as ih =>
    cases ys with
    | nil => cases a <;> simp [postTiles,postTile] at h
    | cons b bs =>
      cases a <;> cases b <;> simp [postTiles,postTile] at h ⊢
      all_goals exact ih h

theorem variant_inj {xs ys : List Bool} {v : Nat}
    (h:variant xs v=variant ys v):xs=ys:=by
  have hh:=congrArg Word.pairs h
  have hh' : (segment (phase 1) 0 i0++postTiles xs)++stretch (phase 1) i0 (param 0 v) [i1] =
      (segment (phase 1) 0 i0++postTiles ys)++stretch (phase 1) i0 (param 0 v) [i1] := by
    simpa [variant,varWord,List.append_assoc] using hh
  exact postTiles_inj (List.append_cancel_left (List.append_cancel_right hh'))

#print axioms variant_birth
#print axioms collapse
#print axioms phase_return
#print axioms variant_inj

theorem steps_append {a b : Nat} {x y z : Word}
    (h : Steps a x y) (h' : Steps b y z) : Steps (a+b) x z := by
  induction h with
  | nil _ => simpa using h'
  | @cons n x v y he hs ih =>
    rw [show n+1+b=n+b+1 by omega]
    exact Steps.cons he (ih h')

theorem baseline_return (u v:Nat) :
    Steps 24 (row 1 u (v+3)) (row 1 (u+6) v) := by
  rw [←row_return]
  exact (Steps.cons (step_1 u (v+3)) (Steps.cons (step_2 u (v+3)) (Steps.cons (step_3 u (v+3)) (Steps.cons (step_4 u (v+3)) (Steps.cons (step_5 u (v+3)) (Steps.cons (step_6 u (v+3)) (Steps.cons (step_7 u (v+3)) (Steps.cons (step_8 u (v+3)) (Steps.cons (step_9 u (v+3)) (Steps.cons (step_10 u (v+3)) (Steps.cons (step_11 u (v+3)) (Steps.cons (step_12 u (v+3)) (Steps.cons (step_13 u (v+3)) (Steps.cons (step_14 u (v+3)) (Steps.cons (step_15 u (v+3)) (Steps.cons (step_16 u (v+3)) (Steps.cons (step_17 u (v+3)) (Steps.cons (step_18 u (v+3)) (Steps.cons (step_19 u (v+3)) (Steps.cons (step_20 u (v+3)) (Steps.cons (step_21 u (v+3)) (Steps.cons (step_22 u (v+3)) (Steps.cons (step_23 u (v+3)) (Steps.cons (step_24 u (v+3)) (Steps.nil _)))))))))))))))))))))))))

theorem baseline_repeat (k u v:Nat) :
    Steps (24*k) (row 1 u (v+3*k)) (row 1 (u+6*k) v) := by
  induction k generalizing u with
  | zero => simp only [Nat.mul_zero,Nat.add_zero]; exact Steps.nil _
  | succ k ih =>
    have h := steps_append (baseline_return u (v+3*k)) (ih (u+6))
    have ha : v+3*k+3=v+3*(k+1) := by omega
    have hb : u+6+6*k=u+6*(k+1) := by omega
    have hc : 24+24*k=24*(k+1) := by omega
    rw [ha,hb,hc] at h
    exact h

theorem phase_return_repeat (bs:List Bool) (v k:Nat) :
    Steps (24*(k+1)) (variant bs (v+3*(k+1)))
      (row 1 (4*bs.length+6*(k+1)) v) := by
  have h := steps_append (phase_return bs (v+3*k)) (baseline_repeat k (4*bs.length+6) v)
  have ha : v+3*k+3=v+3*(k+1) := by omega
  have hb : 4*bs.length+6+6*k=4*bs.length+6*(k+1) := by omega
  have hc : 24+24*k=24*(k+1) := by omega
  rw [ha,hb,hc] at h
  exact h

theorem postTiles_length (bs:List Bool) : (postTiles bs).length=4*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [postTiles,postTile,ih] <;> omega

theorem postTiles_sum (bs:List Bool) : (postTiles bs).sum=36*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [postTiles,postTile,ih] <;> omega

theorem variant_normal (bs:List Bool) (v:Nat) :
    variant bs v = ⟨P1++List.replicate 5 9++postTiles bs++
      List.replicate 7 9++V1++List.replicate (v+19) 18,some 18⟩ := by
  have hA : segment (phase 1) 0 i0=P1++List.replicate 5 9 := by decide +kernel
  have hB : segment (phase 1) i0 i1=List.replicate 7 9++V1++List.replicate 12 18 := by decide +kernel
  have hC : (raw (phase 1)).drop i1=List.replicate 7 18 := by decide +kernel
  have h18 : qAt (phase 1) i1=18 := by decide +kernel
  have hcent : (phase 1).center=some 18 := by decide +kernel
  unfold variant varWord
  simp only [stretch,param,show i1≠i0 by decide,if_false,if_true,hA,hB,hC,h18,hcent]
  rw [show v+19=12+v+7 by omega]
  simp only [repAdd,List.append_assoc]

theorem sum_appendNat (xs ys:List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem phase_mass_same (bs:List Bool) (v k:Nat) :
    (variant bs (v+3*(k+1))).pairs.sum =
      (row 1 (4*bs.length+6*(k+1)) v).pairs.sum := by
  rw [variant_normal,row1_normal]
  simp only [sum_appendNat,List.sum_replicate_nat,postTiles_sum]
  omega

theorem phase_width_delta (bs:List Bool) (v k:Nat) :
    (variant bs (v+3*(k+1))).pairs.length+3*(k+1) =
      (row 1 (4*bs.length+6*(k+1)) v).pairs.length := by
  rw [variant_normal,row1_normal]
  simp [List.length_append,postTiles_length]
  omega

theorem phase_growth_count : (List.ofFn (fun i:Fin 24=>(phase (i.val+1)).g)).sum=6 := by decide +kernel

#print axioms phase_return_repeat
#print axioms phase_mass_same
#print axioms phase_width_delta
#print axioms phase_growth_count

end Fusion196.P53GrowthBranchCycle


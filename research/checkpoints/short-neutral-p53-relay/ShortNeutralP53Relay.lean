import NeutralSingletonRelay
namespace Fusion196.ShortNeutralP53Relay
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase repSum)
open Fusion196.MultiwallCutMacro
open Fusion196.SingletonRelay (repJoin)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def phases : List Phase := [
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<999999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBBBBBBBBBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B56:00000000000000007B9999999999999999",some 4,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWWWWWWWWWWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5AD0000000000000000BLMMMMMMMMMMMMMMMM",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A45472999999999999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBBBBBBBBBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;710000000000000007@8999999999999999>",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000::::::::::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNNNNNNNNNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNND00000000000000000:D::::::::::::::::N",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>5999999999999999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBBBBBBBBBBBB@7A<:A;39?9>;98297>8::977>4853?=1:9961=A6:<<><398:3?2000000000000000?<B9999999999999999",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D::::::::::::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNNNNNNNNNNNND:NNNND::NNNDD000:D:NDD0:D000:ND:DDD0:ND:NNNND00:D:D000000000000000:NNNNNNNNNNNNNNNNNNN",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<9999999999999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBBBBBBBBBBBB=@?62@389;0:39A4B?8B119??89@:7;74099=37?>166:57BA08:5000000000000001;6B0000000000000000",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDDDDDDDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNNNNNNNNNNNND0:D0::D:D::D:ND:D0::ND::ND:D00:::D0:ND00:D0:ND0:D000000000000000:D:D0000000000000000",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B4999999999999999>02?A?;0=<39;?769918?2@1=9B;;933@B;A:>980229A7<5=;>8BBBBBBBBBBBBBBB8>;=5<7A922089>:A;B@339;;B9=1@2?819967?;93<=0;?A?1A0;0000000000000032>@1000000000000000",none,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?:::::::::::::::H0=TVTE;RF>:PI76991CI=J<RNWPEM3>UWPVOHM802=:KBF@RPHCWWWWWWWWWWWWWWLCSPG@FBKM220C:SOVPWJ3>:PPWNG<J=I81996BTEM>QG;PTVI<K;E000000000000003=SJ1000000000000000",1⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def cuts : List Nat := [59,126,194,212]
def param (u v a b i:Nat):Nat:=if i=59 then u else if i=126 then v else if i=194 then a else if i=212 then b else 0
def row (t u v a b:Nat):Word:=word (phase t) (param u v a b) cuts
theorem valid0 : Valid (phase 0) (phase 1) cuts:=by decide +kernel
theorem step0 (u v a b:Nat):CompleteStep (row 0 u v a b) (row 1 u v a b):=step_of_valid _ _ _ _ valid0
theorem valid1 : Valid (phase 1) (phase 2) cuts:=by decide +kernel
theorem step1 (u v a b:Nat):CompleteStep (row 1 u v a b) (row 2 u v a b):=step_of_valid _ _ _ _ valid1
theorem valid2 : Valid (phase 2) (phase 3) cuts:=by decide +kernel
theorem step2 (u v a b:Nat):CompleteStep (row 2 u v a b) (row 3 u v a b):=step_of_valid _ _ _ _ valid2
theorem valid3 : Valid (phase 3) (phase 4) cuts:=by decide +kernel
theorem step3 (u v a b:Nat):CompleteStep (row 3 u v a b) (row 4 u v a b):=step_of_valid _ _ _ _ valid3
def C0_0:List Nat:=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12]
def C0_1:List Nat:=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
def C0_2:List Nat:=[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6,10]
def C0_3:List Nat:=[7,18]
def C0_4:List Nat:=[]
theorem shape0 (u v a b:Nat):
    row 0 u v a b=⟨C0_0++List.replicate (u+16) 9++C0_1++List.replicate (v+16) 18++C0_2++List.replicate (a+16) 0++C0_3++List.replicate (b+16) 9++C0_4,some 4⟩:=by
  change (⟨((C0_0++List.replicate 8 9)++List.replicate u 9++((List.replicate 8 9++C0_1++List.replicate 8 18)++List.replicate v 18++((List.replicate 8 18++C0_2++List.replicate 8 0)++List.replicate a 0++((List.replicate 8 0++C0_3++List.replicate 8 9)++List.replicate b 9++(List.replicate 8 9++C0_4))))),some 4⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 8+u+8=u+16 by omega,show 8+v+8=v+16 by omega,show 8+a+8=a+16 by omega,show 8+b+8=b+16 by omega]
theorem high0 (u v a b:Nat):∃x∈(row 0 u v a b).pairs,9<x ∧ x≠11:=by
  rw [shape0]
  exact ⟨10,by simp [C0_0],by decide,by decide⟩
def C1_0:List Nat:=[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2]
def C1_1:List Nat:=[16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17]
def C1_2:List Nat:=[17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,7,1]
def C1_3:List Nat:=[7,16,8]
def C1_4:List Nat:=[14]
theorem shape1 (u v a b:Nat):
    row 1 u v a b=⟨C1_0++List.replicate (u+15) 9++C1_1++List.replicate (v+15) 18++C1_2++List.replicate (a+15) 0++C1_3++List.replicate (b+15) 9++C1_4,none⟩:=by
  change (⟨((C1_0++List.replicate 7 9)++List.replicate u 9++((List.replicate 8 9++C1_1++List.replicate 7 18)++List.replicate v 18++((List.replicate 8 18++C1_2++List.replicate 7 0)++List.replicate a 0++((List.replicate 8 0++C1_3++List.replicate 7 9)++List.replicate b 9++(List.replicate 8 9++C1_4))))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 7+u+8=u+15 by omega,show 7+v+8=v+15 by omega,show 7+a+8=a+15 by omega,show 7+b+8=b+15 by omega]
theorem high1 (u v a b:Nat):∃x∈(row 1 u v a b).pairs,9<x ∧ x≠11:=by
  rw [shape1]
  exact ⟨10,by simp [C1_0],by decide,by decide⟩
def C2_0:List Nat:=[2,11,1,6,8,1,7,15,9,3,9,4,7,9,10,16,9,11,4,10,8,8,9,11,11,4,14,10,13,15,3,5,17,8,9,9,12,17,5,1,12,8,6,6,4,6,15,9,10,8,14,5]
def C2_1:List Nat:=[13,4,10,8,9,3,12,14,12,12,10,6,17,13,1,6,9,9,10,1,13,15,3,5,8,4,14,7,7,9,10,10,8,14,7,9,2,8,9,11,14,9,15,9,3,11,17,10,12,17,7,16]
def C2_2:List Nat:=[16,7,17,12,10,17,11,3,9,15,9,14,11,9,8,2,9,7,14,8,10,10,9,7,7,14,4,8,5,3,15,13,1,10,9,9,6,1,13,17,6,10,12,12,14,12,3,9,8,10,3,15,2]
def C2_3:List Nat:=[15,12,18]
def C2_4:List Nat:=[]
theorem shape2 (u v a b:Nat):
    row 2 u v a b=⟨C2_0++List.replicate (u+15) 9++C2_1++List.replicate (v+15) 18++C2_2++List.replicate (a+15) 0++C2_3++List.replicate (b+16) 9++C2_4,none⟩:=by
  change (⟨((C2_0++List.replicate 7 9)++List.replicate u 9++((List.replicate 8 9++C2_1++List.replicate 7 18)++List.replicate v 18++((List.replicate 8 18++C2_2++List.replicate 7 0)++List.replicate a 0++((List.replicate 8 0++C2_3++List.replicate 7 9)++List.replicate b 9++(List.replicate 9 9++C2_4))))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 7+u+8=u+15 by omega,show 7+v+8=v+15 by omega,show 7+a+8=a+15 by omega,show 7+b+9=b+16 by omega]
theorem high2 (u v a b:Nat):∃x∈(row 2 u v a b).pairs,9<x ∧ x≠11:=by
  rw [shape2]
  exact ⟨15,by simp [C2_0],by decide,by decide⟩
def C3_0:List Nat:=[5,2,3,12,16,2,15,10,9,7,18,8,15,9,1,14,0,3,10,0,17,17,9,3,3,10,9,2,8,11,7,11,14,18,9,9,5,15,11,3,4,17,12,12,8,13,11,0,1,18,8,12]
def C3_1:List Nat:=[6,10,0,17,18,7,5,10,6,6,1,14,15,7,3,13,9,9,0,4,7,11,7,10,16,9,8,15,15,9,1,1,18,8,15,18,4,17,9,3,10,0,11,9,8,3,16,2,6,15,16,13]
def C3_2:List Nat:=[13,16,15,6,2,16,3,8,9,11,0,10,3,9,17,4,18,15,8,18,1,1,9,15,15,8,9,16,10,7,11,7,4,0,9,9,13,3,7,15,14,1,6,6,10,5,7,18,17,0,8,10,5]
def C3_3:List Nat:=[1,11,6,18]
def C3_4:List Nat:=[]
theorem shape3 (u v a b:Nat):
    row 3 u v a b=⟨C3_0++List.replicate (u+15) 9++C3_1++List.replicate (v+15) 18++C3_2++List.replicate (a+14) 0++C3_3++List.replicate (b+16) 0++C3_4,none⟩:=by
  change (⟨((C3_0++List.replicate 7 9)++List.replicate u 9++((List.replicate 8 9++C3_1++List.replicate 7 18)++List.replicate v 18++((List.replicate 8 18++C3_2++List.replicate 7 0)++List.replicate a 0++((List.replicate 7 0++C3_3++List.replicate 7 0)++List.replicate b 0++(List.replicate 9 0++C3_4))))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 7+u+8=u+15 by omega,show 7+v+8=v+15 by omega,show 7+a+7=a+14 by omega,show 7+b+9=b+16 by omega]
theorem high3 (u v a b:Nat):∃x∈(row 3 u v a b).pairs,9<x ∧ x≠11:=by
  rw [shape3]
  exact ⟨12,by simp [C3_0],by decide,by decide⟩
def C4_0:List Nat:=[10,4,7,5,13,6,11,1,9,16,16,18,10,9,4,8,1,7,0,2,15,15,9,7,7,0,9,5,17,2,16,3,10,17,9,9,12,11,3,7,9,15,6,5,18,7,3,1,3,16,18,4]
def C4_1:List Nat:=[14,0,2,15,17,15,11,0,13,12,3,9,11,15,7,6,9,9,1,8,15,2,16,1,13,9,18,11,11,9,3,3,16,18,11,17,10,14,9,8,0,2,2,9,17,7,12,5,13,11,14,8]
def C4_2:List Nat:=[8,14,11,13,5,12,7,17,9,2,2,0,8,9,14,10,17,11,18,16,3,3,9,11,11,18,9,13,1,16,2,15,8,1,9,9,6,7,15,11,9,3,12,13,0,11,15,17,15,1,17,0,11]
def C4_3:List Nat:=[3,2,14,16,1]
def C4_4:List Nat:=[]
theorem shape4 (u v a b:Nat):
    row 4 u v a b=⟨C4_0++List.replicate (u+15) 9++C4_1++List.replicate (v+15) 18++C4_2++List.replicate (a+14) 0++C4_3++List.replicate (b+15) 0++C4_4,none⟩:=by
  change (⟨((C4_0++List.replicate 7 9)++List.replicate u 9++((List.replicate 8 9++C4_1++List.replicate 7 18)++List.replicate v 18++((List.replicate 8 18++C4_2++List.replicate 7 0)++List.replicate a 0++((List.replicate 7 0++C4_3++List.replicate 6 0)++List.replicate b 0++(List.replicate 9 0++C4_4))))),none⟩:Word)=_
  simp only [List.append_assoc,repJoin,←repSum]
  rw [show 7+u+8=u+15 by omega,show 7+v+8=v+15 by omega,show 7+a+7=a+14 by omega,show 6+b+9=b+15 by omega]
theorem high4 (u v a b:Nat):∃x∈(row 4 u v a b).pairs,9<x ∧ x≠11:=by
  rw [shape4]
  exact ⟨10,by simp [C4_0],by decide,by decide⟩
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms shape0
#print axioms high0
#print axioms shape1
#print axioms high1
#print axioms shape2
#print axioms high2
#print axioms shape3
#print axioms high3
#print axioms shape4
#print axioms high4
end Fusion196.ShortNeutralP53Relay

import BlockCutMacro

namespace Fusion196.FreeGuardAlternatingNine
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.BlockCutMacro
open Fusion196.MultiwallRecharge (Phase)
open Fusion196.MultiwallCutMacro (segment)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases : List Phase := [
⟨":464179;290969A4030211342700?9079?7463692329395115?99999999999999999999993488406076703635239;B93992756887969519<090779;85358999999999999999999999985358;977090<91596978865729939B;93253630767060488439999999999999999999999>250B0B0B0B0B0B0B0B0B0B0B4990409564659090904",none,";D4641B:E2909A:K403021134270;IM0B:I746369232939511@IMMMMMMMMMMMMMMMMMMMMMM34884060767036352>:PLM39927568879695<:F0907B:E8535899999999999999999999998535CEM7709;FM15969788657299>:WEM32536307670604884>::::::::::::::::::::::H25;L;L;L;L;L;L;L;L;L;L;L4990409564659090904",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<>626;5999999999999999999999=7<@<4667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBBBBBBBBBBBBBBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==7664<@<7=9999999999999999999994775999999999999999999999==B9449>;::;>999994",some 8,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNND00:D::::::::::::::::::::::D:NND000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNNNNNNNNNNNNNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND000:NND:DDDDDDDDDDDDDDDDDDDDDD000::::::::::::::::::::::NNDD0::NNNNNDDDDDD0",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;3669=4=2<9999999999999999999996@5>59<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBBBBBBBBBBBBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<95>5@69999999999999999999999>>;99999999999999999999978A9999942249999999",some 16,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00::D:D:DDDDDDDDDDDDDDDDDDDDDD:D:D::NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNNNNNNNNNNNNNNNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NNDD:D:D:::::::::::::::::::::::NNDDDDDDDDDDDDDDDDDDDDDD0:DDDDDD000::::::::",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:664999999999999999999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBBBBBBBBBBBBBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>99999999999999999999999:3999999999999999999999?A>9999994499999999",some 12,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::::::::::::::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNNNNNNNNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNNNNNNNNNNNNNNNNNNNNNNNNND::::::::::::::::::::::NNDDDDDDD0:::::::::",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<9999999999999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBBBBBBBBBBBBBBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B56:0000000000000000000000018999999999999999999999;@99999999999999999",some 4,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWWWWWWWWWWWWWWWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5AD000000000000000000000001C:::::::::::::::::::::PJMMMMMMMMMMMMMMMMM",1⟩,
⟨"15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A454729999999999999999999999@;>=>16766538@:29>>:67;<3<6==4554739;39?@>74;?8568=ABBBBBBBBBBBBBBBBBBBBA=8658?;47>@?93;9374554==6<3<;76:>>92:@83566761>=>;71000000000000000000000019B999999999999999999991969999999999999999>",none,"00:NNND0:ND00::D::NNNNND0:D:D0:ND00::D0:NNNNNNND0000:::::::::::::::::::::::NNNND0000000:ND::NND0:ND:D:ND00000::D::NND0:ND000:NNNNNNNNNNNNNNNNNNNNNNND000:ND0:NNDD:DD00000:ND:D:ND0:NNDD:ND0000000:NNND000000000000000000000000::DDDDDDDDDDDDDDDDDDDDD00:::::::::::::::::N",0⟩,
⟨"2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>59999999999999999999999=4:893<><<:6A=1699:1=?3584>779::8>79289;>9?93;A:<A7@BBBBBBBBBBBBBBBBBBBB@7A<:A;39?9>;98297>8::977>4853?=1:9961=A6:<<><398:3?2000000000000000000000039@999999999999999999993B=99999999999999999",none,"0:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D:::::::::::::::::::::::D:D00:NNNND:ND0:::D:ND000:D0::ND:D000::NNNDD:NNNND:NNNNNNNNNNNNNNNNNNNNND:NNNND::NNNDD000:D:NDD0:D000:ND:DDD0:ND:NNNND00:D:D00000000000000000000000::DDDDDDDDDDDDDDDDDDDDD:NNNNNNNNNNNNNNNNNNN",0⟩,
⟨"523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<99999999999999999999996:0AB75:661>?73=99047;7:@98??911B8?B4A93:0;983@26?@=BBBBBBBBBBBBBBBBBBBB=@?62@389;0:39A4B?8B119??89@:7;74099=37?>166:57BA08:5000000000000000000000079<999999999999999999998A800000000000000000",none,"000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDDDDDDDDDDDDDDDDDDDDD:D:ND0:D00:ND0:DDD00:D:NDD:NDD0:D:ND:DD:D:DD0:D0:NNNNNNNNNNNNNNNNNNNNNNNNND0:D0::D:D::D:ND:D0::ND::ND:D00:::D0:ND00:D0:ND0:D00000000000000000000000::DDDDDDDDDDDDDDDDDDDDD:D000000000000000000",0⟩,
⟨":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B49999999999999999999999>02?A?;0=<39;?769918?2@1=9B;;933@B;A:>980229A7<5=;>8BBBBBBBBBBBBBBBBBBBB8>;=5<7A922089>:A;B@339;;B9=1@2?819967?;93<=0;?A?1A0;0000000000000000000000?9499999999999999999999B>A00000000000000000",none,";D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?::::::::::::::::::::::H0=TVTE;RF>:PI76991CI=J<RNWPEM3>UWPVOHM802=:KBF@RPHCWWWWWWWWWWWWWWWWWWWLCSPG@FBKM220C:SOVPWJ3>:PPWNG<J=I81996BTEM>QG;PTVI<K;E000000000000000000000;IM?::::::::::::::::::::WSK00000000000000000",1⟩
]
def phase (t:Nat):Phase:=phases.getD t ⟨"",none,"",0⟩
def cuts : List (Nat×Nat):=[(57,1),(130,1),(203,1),(228,2),(257,2)]
def param (u v w j k i:Nat):Nat:=if i=57 then u else if i=130 then v else if i=203 then w else if i=228 then j else if i=257 then k else 0
def row (t u v w j k:Nat):Word:=word (phase t) (param u v w j k) cuts
theorem valid0 : Valid (phase 0) (phase 1) cuts:=by decide +kernel
theorem clock0 (u v w j k:Nat):CompleteStep (row 0 u v w j k) (row 1 u v w j k):=step_of_valid _ _ _ _ valid0
theorem valid1 : Valid (phase 1) (phase 2) cuts:=by decide +kernel
theorem clock1 (u v w j k:Nat):CompleteStep (row 1 u v w j k) (row 2 u v w j k):=step_of_valid _ _ _ _ valid1
theorem valid2 : Valid (phase 2) (phase 3) cuts:=by decide +kernel
theorem clock2 (u v w j k:Nat):CompleteStep (row 2 u v w j k) (row 3 u v w j k):=step_of_valid _ _ _ _ valid2
theorem valid3 : Valid (phase 3) (phase 4) cuts:=by decide +kernel
theorem clock3 (u v w j k:Nat):CompleteStep (row 3 u v w j k) (row 4 u v w j k):=step_of_valid _ _ _ _ valid3
theorem valid4 : Valid (phase 4) (phase 5) cuts:=by decide +kernel
theorem clock4 (u v w j k:Nat):CompleteStep (row 4 u v w j k) (row 5 u v w j k):=step_of_valid _ _ _ _ valid4
theorem valid5 : Valid (phase 5) (phase 6) cuts:=by decide +kernel
theorem clock5 (u v w j k:Nat):CompleteStep (row 5 u v w j k) (row 6 u v w j k):=step_of_valid _ _ _ _ valid5
theorem valid6 : Valid (phase 6) (phase 7) cuts:=by decide +kernel
theorem clock6 (u v w j k:Nat):CompleteStep (row 6 u v w j k) (row 7 u v w j k):=step_of_valid _ _ _ _ valid6
theorem valid7 : Valid (phase 7) (phase 8) cuts:=by decide +kernel
theorem clock7 (u v w j k:Nat):CompleteStep (row 7 u v w j k) (row 8 u v w j k):=step_of_valid _ _ _ _ valid7
theorem tile_births :
    segment (phase 0) 57 58=[9] ∧ segment (phase 0) 130 131=[9] ∧
    segment (phase 0) 203 204=[9] ∧ segment (phase 0) 228 230=[0,18] ∧
    segment (phase 0) 257 259=[0,9] ∧ segment (phase 1) 130 131=[18] ∧
    segment (phase 1) 228 230=[9,9] ∧ segment (phase 4) 203 204=[0] ∧
    segment (phase 4) 257 259=[9,9] ∧ segment (phase 7) 257 259=[0,0] ∧
    segment (phase 8) 57 58=[9] ∧ segment (phase 8) 130 131=[18] ∧
    segment (phase 8) 203 204=[0] ∧ segment (phase 8) 228 230=[9,9] ∧
    segment (phase 8) 257 259=[0,0] :=by decide +kernel
theorem true_centers :
    (phase 0).center=none ∧ (phase 1).center=some 8 ∧
    (phase 2).center=some 16 ∧ (phase 3).center=some 12 ∧ (phase 4).center=some 4 ∧
    (phase 5).center=none ∧ (phase 6).center=none ∧ (phase 7).center=none ∧
    (phase 8).center=none :=by decide +kernel
theorem mem_prefix (p:Phase) (u v w j k x:Nat) (hx:x∈segment p 0 57):
    x∈(word p (param u v w j k) cuts).pairs :=by
  unfold word cuts
  simp only [stretch]
  exact List.mem_append_left _ (List.mem_append_left _ hx)
theorem high0 (u v w j k:Nat):∃x∈(row 0 u v w j k).pairs,9<x ∧ x≠11:=by
  exact ⟨10,mem_prefix _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high1 (u v w j k:Nat):∃x∈(row 1 u v w j k).pairs,9<x ∧ x≠11:=by
  exact ⟨10,mem_prefix _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high2 (u v w j k:Nat):∃x∈(row 2 u v w j k).pairs,9<x ∧ x≠11:=by
  exact ⟨17,mem_prefix _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high3 (u v w j k:Nat):∃x∈(row 3 u v w j k).pairs,9<x ∧ x≠11:=by
  exact ⟨16,mem_prefix _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high4 (u v w j k:Nat):∃x∈(row 4 u v w j k).pairs,9<x ∧ x≠11:=by
  exact ⟨10,mem_prefix _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high5 (u v w j k:Nat):∃x∈(row 5 u v w j k).pairs,9<x ∧ x≠11:=by
  exact ⟨10,mem_prefix _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high6 (u v w j k:Nat):∃x∈(row 6 u v w j k).pairs,9<x ∧ x≠11:=by
  exact ⟨15,mem_prefix _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high7 (u v w j k:Nat):∃x∈(row 7 u v w j k).pairs,9<x ∧ x≠11:=by
  exact ⟨12,mem_prefix _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
theorem high8 (u v w j k:Nat):∃x∈(row 8 u v w j k).pairs,9<x ∧ x≠11:=by
  exact ⟨10,mem_prefix _ _ _ _ _ _ _ (by decide +kernel),by decide,by decide⟩
#print axioms clock0
#print axioms clock1
#print axioms clock2
#print axioms clock3
#print axioms clock4
#print axioms clock5
#print axioms clock6
#print axioms clock7
#print axioms tile_births
#print axioms true_centers
#print axioms high0
#print axioms high1
#print axioms high2
#print axioms high3
#print axioms high4
#print axioms high5
#print axioms high6
#print axioms high7
#print axioms high8
theorem copies_rep (n k x:Nat):copies (List.replicate n x) k=List.replicate (n*k) x:=by
  induction k with
  |zero=>rfl
  |succ k ih=>simp only [copies,ih,List.replicate_append_replicate,Nat.mul_succ,Nat.add_comm]
theorem copies_add (x:List Nat) (a b:Nat):copies x (a+b)=copies x a++copies x b:=by
  induction a with
  |zero=>simp [copies]
  |succ a ih=>rw [Nat.succ_add,copies,copies,ih,List.append_assoc]
theorem repJoin (a b x:Nat) (s:List Nat):List.replicate a x++(List.replicate b x++s)=List.replicate (a+b) x++s:=by
  rw [←List.append_assoc,List.replicate_append_replicate]
theorem blockJoin (x:List Nat) (a b:Nat) (s:List Nat):copies x a++(copies x b++s)=copies x (a+b)++s:=by
  rw [←List.append_assoc,←copies_add]
def C0_0:List Nat:=[10,4,6,4,1,7,9,11,2,9,0,9,6,9,17,4,0,3,0,2,1,1,3,4,2,7,0,0,15,9,0,7,9,15,7,4,6,3,6,9,2,3,2,9,3,9,5,1,1,5,15]
def C0_1:List Nat:=[3,4,8,8,4,0,6,0,7,6,7,0,3,6,3,5,2,3,9,11,18,9,3,9,9,2,7,5,6,8,8,7,9,6,9,5,1,9,12,0,9,0,7,7,9,11,8,5,3,5,8]
def C0_2:List Nat:=[8,5,3,5,8,11,9,7,7,0,9,0,12,9,1,5,9,6,9,7,8,8,6,5,7,2,9,9,3,9,18,11,9,3,2,5,3,6,3,0,7,6,7,0,6,0,4,8,8,4,3]
def C0_3:List Nat:=[14,2,5]
def C0_4:List Nat:=[4,9,9,0,4,0,9,5,6,4,6,5,9]
def C0_5:List Nat:=[0,4]
theorem shape0 (u v w j k:Nat):row 0 u v w j k=⟨C0_0++List.replicate (u+22) 9++C0_1++List.replicate (v+22) 9++C0_2++List.replicate (w+22) 9++C0_3++copies [0,18] (j+11)++C0_4++copies [0,9] (k+2)++C0_5,none⟩:=by
  change (⟨((C0_0++List.replicate 6 9)++copies (List.replicate 1 9) u++((List.replicate 16 9++C0_1++List.replicate 6 9)++copies (List.replicate 1 9) v++((List.replicate 16 9++C0_2++List.replicate 6 9)++copies (List.replicate 1 9) w++((List.replicate 16 9++C0_3++copies [0,18] 3)++copies [0,18] j++((copies [0,18] 8++C0_4++copies [0,9] 0)++copies [0,9] k++(copies [0,9] 2++C0_5)))))),none⟩:Word)=_
  simp only [copies_rep,Nat.one_mul,List.append_assoc,repJoin,blockJoin,List.replicate_append_replicate]
  rw [show 6+u+16=u+22 by omega,
      show 6+v+16=v+22 by omega,
      show 6+w+16=w+22 by omega,
      show 3+(j+8)=j+11 by omega,
      show 0+(k+2)=k+2 by omega]
def C4_0:List Nat:=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12]
def C4_1:List Nat:=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
def C4_2:List Nat:=[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6,10]
def C4_3:List Nat:=[1,8]
def C4_4:List Nat:=[11,16]
def C4_5:List Nat:=[]
theorem shape4 (u v w j k:Nat):row 4 u v w j k=⟨C4_0++List.replicate (u+23) 9++C4_1++List.replicate (v+21) 18++C4_2++List.replicate (w+23) 0++C4_3++List.replicate (2*j+21) 9++C4_4++List.replicate (2*k+17) 9++C4_5,some 4⟩:=by
  change (⟨((C4_0++List.replicate 6 9)++copies (List.replicate 1 9) u++((List.replicate 17 9++C4_1++List.replicate 5 18)++copies (List.replicate 1 18) v++((List.replicate 16 18++C4_2++List.replicate 5 0)++copies (List.replicate 1 0) w++((List.replicate 18 0++C4_3++List.replicate 5 9)++copies (List.replicate 2 9) j++((List.replicate 16 9++C4_4++List.replicate 11 9)++copies (List.replicate 2 9) k++(List.replicate 6 9++C4_5)))))),some 4⟩:Word)=_
  simp only [copies_rep,Nat.one_mul,List.append_assoc,repJoin,blockJoin,List.replicate_append_replicate]
  rw [show 6+u+17=u+23 by omega,
      show 5+v+16=v+21 by omega,
      show 5+w+18=w+23 by omega,
      show 5+2*j+16=2*j+21 by omega,
      show 11+2*k+6=2*k+17 by omega]
def C8_0:List Nat:=[10,4,7,5,13,6,11,1,9,16,16,18,10,9,4,8,1,7,0,2,15,15,9,7,7,0,9,5,17,2,16,3,10,17,9,9,12,11,3,7,9,15,6,5,18,7,3,1,3,16,18,4]
def C8_1:List Nat:=[14,0,2,15,17,15,11,0,13,12,3,9,11,15,7,6,9,9,1,8,15,2,16,1,13,9,18,11,11,9,3,3,16,18,11,17,10,14,9,8,0,2,2,9,17,7,12,5,13,11,14,8]
def C8_2:List Nat:=[8,14,11,13,5,12,7,17,9,2,2,0,8,9,14,10,17,11,18,16,3,3,9,11,11,18,9,13,1,16,2,15,8,1,9,9,6,7,15,11,9,3,12,13,0,11,15,17,15,1,17,0,11]
def C8_3:List Nat:=[15,9,4]
def C8_4:List Nat:=[18,14,17]
def C8_5:List Nat:=[]
theorem shape8 (u v w j k:Nat):row 8 u v w j k=⟨C8_0++List.replicate (u+22) 9++C8_1++List.replicate (v+20) 18++C8_2++List.replicate (w+22) 0++C8_3++List.replicate (2*j+20) 9++C8_4++List.replicate (2*k+17) 0++C8_5,none⟩:=by
  change (⟨((C8_0++List.replicate 5 9)++copies (List.replicate 1 9) u++((List.replicate 17 9++C8_1++List.replicate 4 18)++copies (List.replicate 1 18) v++((List.replicate 16 18++C8_2++List.replicate 4 0)++copies (List.replicate 1 0) w++((List.replicate 18 0++C8_3++List.replicate 4 9)++copies (List.replicate 2 9) j++((List.replicate 16 9++C8_4++List.replicate 10 0)++copies (List.replicate 2 0) k++(List.replicate 7 0++C8_5)))))),none⟩:Word)=_
  simp only [copies_rep,Nat.one_mul,List.append_assoc,repJoin,blockJoin,List.replicate_append_replicate]
  rw [show 5+u+17=u+22 by omega,
      show 4+v+16=v+20 by omega,
      show 4+w+18=w+22 by omega,
      show 4+2*j+16=2*j+20 by omega,
      show 10+2*k+7=2*k+17 by omega]
#print axioms shape0
#print axioms shape4
#print axioms shape8
end Fusion196.FreeGuardAlternatingNine

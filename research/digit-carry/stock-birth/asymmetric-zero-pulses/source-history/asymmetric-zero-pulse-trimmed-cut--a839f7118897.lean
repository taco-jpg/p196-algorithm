import BlockCutMacro

namespace Fusion196.AsymmetricZeroPulseTrimmedCut
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase)
open Fusion196.BlockCutMacro
open Fusion196.MultiwallCutMacro (segment)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases : List Phase := [
  ⟨"2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>899:4A99A48>=63A78<B209AB@:992936>1>419=9@A494@;1AB<?7@BBB@7?<BA1;@494A@9=914>1>639299:@BA902B<87A36=>84A99?B@4400002;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>599>;<<><>663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;200",some 0,"0:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D:::D:NNND0:ND0:D0:ND0::NNNDDD000:D:D0::NNND00:ND:NNND:NNNND:NNND:ND00:NNNDD0:D:D000:::NNNDD0:ND0:D0:ND0:NNNNND000000:D0000:DD000::NNND:D0::ND:NNND0:D:::ND0:D0000:NND:D:::NNNNNND00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D000",0⟩,
  ⟨"527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B990:?00?9A97=7>?A5A519?B>1995B6=84893970>?9B9=34?B6;@=BBB=@;6B?43=9B9?>07939848=6B5991>B?915A5A?>7=79A9?00<B=980000523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<999466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@3332500",some 0,"000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:DDD:ND0:NNDD:D:NND:D0::NND000:D:D0000000:NNNNND0:ND:NNNNNNNND:ND0:NNNNND0000000:D:D000:NNDD0:D:NND:D::NND0:NNDD0000000:ND:NDD:D:DD:D0:D:NDD0:DD0:D:NNDDD:ND0:NND:ND0:D:DDDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D0000000",0⟩,
  ⟨":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@9921;11;0?9@6@9<?<>;39;B93BB;@>6A8@B6B>19<0B0779;A>3>8BBB8>3>A;9770B0<91>B6B@8A6>@;BB39B;93;><?<9@6@9?0;115B79A0000:475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B49999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:00",some 0,";D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVJMM2<E1<E;TNJAUNQTQSE>:PLM>WWPUHAKCULAWH<:F;L07B:PVH>HCWWLCH>SVEM77;L;FM<SLAWJCKASUPWL>:WEM>PSQTQNJAUNI;E11@LB:K000;D47@GAE<:UUWDM48170=TIM7709@K=J>OVNNQE3B:I6@L731>UL?::::QG;HM7@I6AJ820CVOF175AD@:USNSL?L5AL0BVD2;RUUNF766?D00",1⟩,
  ⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???69<333232667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==7662326>@A7800015;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>99927454A<;<<=?:28@9448<;76?6<55>==>;?97?9324;>73:=<:5100",none,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNNNNNNND::D00000000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND000000:NND000000:NNND0:D:NND:NDD000:D:ND::NNNND000000:ND:NNNND0:NNNDDDD0000:NNNNNNND0:DD00:ND0:D:D0:NNNNNDD:DD00:ND0:NNND0000",0⟩,
  ⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>94766464<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<464=9>??@0002;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>899995>8:9?64668<15A<998A53?=:>4;;988:4;9@:974939?71861;200",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00:NNNNNNDD000000:NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NND00:NNNNND000:D000:D0:NND000::ND:D:NNNDDD000::ND0:ND:ND0:ND000:D00000:D:NND0000:D0:NDDD:D0:NNND:NDD0:D:NNNDD000::D0000:D000",0⟩,
  ⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:664999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<970:<<=100527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38ABBBB;8B10;=8<<A43;?599B>;7;829:339AA0:30>19?8B79:?2@<32500",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::DD0:NNND00000:D0:ND00000:NNNNNNND:D:NNND00::ND:D00:D:DD00:ND0:NNNNND:D0:ND:NND0:ND:::NND:D0::D0::ND:D0:D::D:D::ND:ND00000",0⟩,
  ⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<9999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;949?11667300:4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A?BBBB3B@3137B56?973;<99A:3@2A590779??2071849:B@@91;6=574:00",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?:I1166730;D?I41B:PPL;LA:K4;F0=D<F4270;IM0B:I746369=F29>LBVKBVTWWWL>WJ313BL5AIM7>PQNNVD>J=K5907B:TI20718?:OWUJM<EAG57?D00",1⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def cuts : List (Nat × Nat) := [(53,1),(107,1),(165,1),(220,1),(275,1)]
def weights (u v w k z : Nat) (i : Nat) : Nat :=
  if i=53 then u else if i=107 then v else if i=165 then w
  else if i=220 then k else if i=275 then z else 0
def row (t u v w k z : Nat) : Word :=
  word (phase t) (weights u v w k z) cuts

theorem valid0 : Valid (phase 0) (phase 1) cuts := by decide +kernel
theorem step0 (u v w k z : Nat) :
    CompleteStep (row 0 u v w k z) (row 1 u v w k z) :=
  step_of_valid (phase 0) (phase 1) cuts (weights u v w k z) valid0
#print axioms step0

theorem valid1 : Valid (phase 1) (phase 2) cuts := by decide +kernel
theorem step1 (u v w k z : Nat) :
    CompleteStep (row 1 u v w k z) (row 2 u v w k z) :=
  step_of_valid (phase 1) (phase 2) cuts (weights u v w k z) valid1
#print axioms step1

theorem valid2 : Valid (phase 2) (phase 3) cuts := by decide +kernel
theorem step2 (u v w k z : Nat) :
    CompleteStep (row 2 u v w k z) (row 3 u v w k z) :=
  step_of_valid (phase 2) (phase 3) cuts (weights u v w k z) valid2
#print axioms step2

theorem valid3 : Valid (phase 3) (phase 4) cuts := by decide +kernel
theorem step3 (u v w k z : Nat) :
    CompleteStep (row 3 u v w k z) (row 4 u v w k z) :=
  step_of_valid (phase 3) (phase 4) cuts (weights u v w k z) valid3
#print axioms step3

theorem valid4 : Valid (phase 4) (phase 5) cuts := by decide +kernel
theorem step4 (u v w k z : Nat) :
    CompleteStep (row 4 u v w k z) (row 5 u v w k z) :=
  step_of_valid (phase 4) (phase 5) cuts (weights u v w k z) valid4
#print axioms step4

theorem valid5 : Valid (phase 5) (phase 6) cuts := by decide +kernel
theorem step5 (u v w k z : Nat) :
    CompleteStep (row 5 u v w k z) (row 6 u v w k z) :=
  step_of_valid (phase 5) (phase 6) cuts (weights u v w k z) valid5
#print axioms step5

theorem high0 (u v w k z : Nat) :
    ∃ q ∈ (row 0 u v w k z).pairs, 9<q ∧ q≠11 := by
  refine ⟨17, ?_, by decide, by decide⟩
  have hm : 17 ∈ segment (phase 0) 0 53 := by decide +kernel
  change 17 ∈ stretch (phase 0) 0 (weights u v w k z) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high0

theorem high1 (u v w k z : Nat) :
    ∃ q ∈ (row 1 u v w k z).pairs, 9<q ∧ q≠11 := by
  refine ⟨12, ?_, by decide, by decide⟩
  have hm : 12 ∈ segment (phase 1) 0 53 := by decide +kernel
  change 12 ∈ stretch (phase 1) 0 (weights u v w k z) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high1

theorem high2 (u v w k z : Nat) :
    ∃ q ∈ (row 2 u v w k z).pairs, 9<q ∧ q≠11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  have hm : 10 ∈ segment (phase 2) 0 53 := by decide +kernel
  change 10 ∈ stretch (phase 2) 0 (weights u v w k z) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high2

theorem high3 (u v w k z : Nat) :
    ∃ q ∈ (row 3 u v w k z).pairs, 9<q ∧ q≠11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  have hm : 10 ∈ segment (phase 3) 0 53 := by decide +kernel
  change 10 ∈ stretch (phase 3) 0 (weights u v w k z) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high3

theorem high4 (u v w k z : Nat) :
    ∃ q ∈ (row 4 u v w k z).pairs, 9<q ∧ q≠11 := by
  refine ⟨17, ?_, by decide, by decide⟩
  have hm : 17 ∈ segment (phase 4) 0 53 := by decide +kernel
  change 17 ∈ stretch (phase 4) 0 (weights u v w k z) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high4

theorem high5 (u v w k z : Nat) :
    ∃ q ∈ (row 5 u v w k z).pairs, 9<q ∧ q≠11 := by
  refine ⟨16, ?_, by decide, by decide⟩
  have hm : 16 ∈ segment (phase 5) 0 53 := by decide +kernel
  change 16 ∈ stretch (phase 5) 0 (weights u v w k z) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high5

theorem high6 (u v w k z : Nat) :
    ∃ q ∈ (row 6 u v w k z).pairs, 9<q ∧ q≠11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  have hm : 10 ∈ segment (phase 6) 0 53 := by decide +kernel
  change 10 ∈ stretch (phase 6) 0 (weights u v w k z) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high6
end Fusion196.AsymmetricZeroPulseTrimmedCut

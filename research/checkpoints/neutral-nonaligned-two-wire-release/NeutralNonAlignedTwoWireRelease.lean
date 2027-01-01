import BlockCutMacro

namespace Fusion196.NeutralNonAlignedTwoWireRelease
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase)
open Fusion196.BlockCutMacro
open Fusion196.MultiwallCutMacro (segment)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases : List Phase := [
  ⟨"A:981222221?A1:6>999999994=5>999999994<8A13A@@@@@A:981",none,";VDM8122222<TK<DAHMMMMMMMM?G@HMMMMMMMM?FCK1>VUUUUUVDM81",1⟩,
  ⟨"890B93444437>927;49999999>89:49999999>7;@94;?>>>>?90B9",some 2,"000:DD000000:DD0:D::::::::D::D::::::::D:NDD:NNNNNNDD:DD",0⟩,
  ⟨"@B1@9788886?895?2:99999998B90:99999998@3=9:3<::::;92@9",some 6,";UL<JM78888AI89@I=DMMMMMMMCLM;DMMMMMMMCJ>RND>QOOOOEM=JM",1⟩,
  ⟨"7@:86A?@@@><>A>;830999999BA8:10999999B?:74146422231<96@",none,"0:ND0:NNNNNNNNNND00:::::::ND:D0:::::::NND0000000000:DD:N",0⟩,
  ⟨"?=1A=?<>>>:6:@:3A61999999A?B031999999A<1?828<84446349>=",none,";TG<VRTQSSSDAOUD>K6<::::::VTL03<::::::VF<I82CF844463?:SR",1⟩,
  ⟨"6:59<:98::677884;>7;999997>?934;999997;47>::;;<88:97>49",some 8,"0:D::NDD:ND00000:ND:DDDDDD:NDD0:DDDDDD:D0:NNNNND0:DD:D00",0⟩,
  ⟨"=0<9519B11=>>@@939@299999@9;979299999@29?922445AA09@89B",some 16,";G;FM5<:L1<RSSUJM>:J=:::::UNEM79=:::::J=:IM2244@VK;:JC:W",1⟩,
  ⟨"4432?6;8:259:<>6==69<99996721A@;<999969<55<4689=@8:6?B8@",none,"0000:D:D:D0::NND:ND::DDDDD000:NNNDDDDD::D0:D00::ND:D:ND:N",0⟩,
  ⟨"8865:>2B05;9169>77>949999=>43?>459999>94;;49<A97=B0>;AB=",none,"0000:ND:D0:DD0::D0:DD:::::ND0:ND0:::::DD:ND::NDD:ND:NNNNN",0⟩,
  ⟨"@@<;196@1;293=98??89:99997997;99;999989:33:95?9@7A294@B8",none,";UUQE19AJ<E29>GMCTIC:DMMMM799BPNNEMMMMC:D3>DM@TNJBK29?UL8",1⟩,
  ⟨"7>:53:?=834;<73B><>B00999A@B@92021999BB04640?;67>?:;=;@A",some 16,"0:ND0:NND00:ND0:NNNND0::::NNNDD000::::ND0000:ND0:NNNNNNNN",0⟩,
  ⟨"?91;71<7A6935?7A:6:A11999?>B=95043999AA18<81;3=?9<2484>@",some 14,";IM<E7<FBK693@IBVDAOK1<:::TSWGM504>:::VK1CF8<E>RTNF248?SU",1⟩,
  ⟨"65;3984:?>?<8;=?977992;995;>=3?547=997@99;;9357:6356<<9<<",none,"00:D000:NNNND:NNDD0000:DDD:NND:D00:DDD:NNNNDD00:D000:NNNNN",0⟩,
  ⟨"<;27B@91<:<5B38;9?>BB5299<3:78:;8?699@=004397:?0=6:=56066",none,";QE2BWJM<QOF@L3CPNTSWL5=::F>D7COECIA::UG00439BOI;GAOG56066",1⟩,
  ⟨"3549@@6;4448><;:26;>B>7<92648?93:><@96;4047<@8764:759;66<",some 12,"000::ND:D000:NNND0:NNND:DD000:DD:NNNDD:D000:ND000:D0::D0:N",0⟩,
  ⟨"6:99==>2988A96415=3:B9@495<8A:981:6=9>2908?5=A><90?;92==5",some 6,"0:NNNNND000:DD000:D:NNND00:D:NDD0:D:NND000:D:NNNDD:NDD:ND0",0⟩,
  ⟨"=1008895B@A>9=82;681B0=9B;4B?19A30>7095B0A:<7@:592;39677;",some 12,";G100889@WUVSNG8=E68<L;RNWE?WI<:K3;H709@L;VOFBUD59=E3967BP",1⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def cuts : List (Nat × Nat) := [(24,1),(36,1)]
def weights (u v : Nat) (i : Nat) : Nat :=
  if i=24 then u else if i=36 then v else 0
def row (t u v : Nat) : Word :=
  word (phase t) (weights u v) cuts

theorem valid0 : Valid (phase 0) (phase 1) cuts := by decide +kernel
theorem step0 (u v : Nat) :
    CompleteStep (row 0 u v) (row 1 u v) :=
  step_of_valid (phase 0) (phase 1) cuts (weights u v) valid0
#print axioms step0

theorem valid1 : Valid (phase 1) (phase 2) cuts := by decide +kernel
theorem step1 (u v : Nat) :
    CompleteStep (row 1 u v) (row 2 u v) :=
  step_of_valid (phase 1) (phase 2) cuts (weights u v) valid1
#print axioms step1

theorem valid2 : Valid (phase 2) (phase 3) cuts := by decide +kernel
theorem step2 (u v : Nat) :
    CompleteStep (row 2 u v) (row 3 u v) :=
  step_of_valid (phase 2) (phase 3) cuts (weights u v) valid2
#print axioms step2

theorem valid3 : Valid (phase 3) (phase 4) cuts := by decide +kernel
theorem step3 (u v : Nat) :
    CompleteStep (row 3 u v) (row 4 u v) :=
  step_of_valid (phase 3) (phase 4) cuts (weights u v) valid3
#print axioms step3

theorem valid4 : Valid (phase 4) (phase 5) cuts := by decide +kernel
theorem step4 (u v : Nat) :
    CompleteStep (row 4 u v) (row 5 u v) :=
  step_of_valid (phase 4) (phase 5) cuts (weights u v) valid4
#print axioms step4

theorem valid5 : Valid (phase 5) (phase 6) cuts := by decide +kernel
theorem step5 (u v : Nat) :
    CompleteStep (row 5 u v) (row 6 u v) :=
  step_of_valid (phase 5) (phase 6) cuts (weights u v) valid5
#print axioms step5

theorem valid6 : Valid (phase 6) (phase 7) cuts := by decide +kernel
theorem step6 (u v : Nat) :
    CompleteStep (row 6 u v) (row 7 u v) :=
  step_of_valid (phase 6) (phase 7) cuts (weights u v) valid6
#print axioms step6

theorem valid7 : Valid (phase 7) (phase 8) cuts := by decide +kernel
theorem step7 (u v : Nat) :
    CompleteStep (row 7 u v) (row 8 u v) :=
  step_of_valid (phase 7) (phase 8) cuts (weights u v) valid7
#print axioms step7

theorem valid8 : Valid (phase 8) (phase 9) cuts := by decide +kernel
theorem step8 (u v : Nat) :
    CompleteStep (row 8 u v) (row 9 u v) :=
  step_of_valid (phase 8) (phase 9) cuts (weights u v) valid8
#print axioms step8

theorem valid9 : Valid (phase 9) (phase 10) cuts := by decide +kernel
theorem step9 (u v : Nat) :
    CompleteStep (row 9 u v) (row 10 u v) :=
  step_of_valid (phase 9) (phase 10) cuts (weights u v) valid9
#print axioms step9

theorem valid10 : Valid (phase 10) (phase 11) cuts := by decide +kernel
theorem step10 (u v : Nat) :
    CompleteStep (row 10 u v) (row 11 u v) :=
  step_of_valid (phase 10) (phase 11) cuts (weights u v) valid10
#print axioms step10

theorem valid11 : Valid (phase 11) (phase 12) cuts := by decide +kernel
theorem step11 (u v : Nat) :
    CompleteStep (row 11 u v) (row 12 u v) :=
  step_of_valid (phase 11) (phase 12) cuts (weights u v) valid11
#print axioms step11

theorem valid12 : Valid (phase 12) (phase 13) cuts := by decide +kernel
theorem step12 (u v : Nat) :
    CompleteStep (row 12 u v) (row 13 u v) :=
  step_of_valid (phase 12) (phase 13) cuts (weights u v) valid12
#print axioms step12

theorem valid13 : Valid (phase 13) (phase 14) cuts := by decide +kernel
theorem step13 (u v : Nat) :
    CompleteStep (row 13 u v) (row 14 u v) :=
  step_of_valid (phase 13) (phase 14) cuts (weights u v) valid13
#print axioms step13

theorem valid14 : Valid (phase 14) (phase 15) cuts := by decide +kernel
theorem step14 (u v : Nat) :
    CompleteStep (row 14 u v) (row 15 u v) :=
  step_of_valid (phase 14) (phase 15) cuts (weights u v) valid14
#print axioms step14

theorem valid15 : Valid (phase 15) (phase 16) cuts := by decide +kernel
theorem step15 (u v : Nat) :
    CompleteStep (row 15 u v) (row 16 u v) :=
  step_of_valid (phase 15) (phase 16) cuts (weights u v) valid15
#print axioms step15


theorem high0 (u v : Nat) :
    ∃ q ∈ (row 0 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨17, ?_, by decide, by decide⟩
  have hm : 17 ∈ segment (phase 0) 0 24 := by decide +kernel
  change 17 ∈ stretch (phase 0) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high0

theorem high1 (u v : Nat) :
    ∃ q ∈ (row 1 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨18, ?_, by decide, by decide⟩
  have hm : 18 ∈ segment (phase 1) 0 24 := by decide +kernel
  change 18 ∈ stretch (phase 1) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high1

theorem high2 (u v : Nat) :
    ∃ q ∈ (row 2 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨16, ?_, by decide, by decide⟩
  have hm : 16 ∈ segment (phase 2) 0 24 := by decide +kernel
  change 16 ∈ stretch (phase 2) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high2

theorem high3 (u v : Nat) :
    ∃ q ∈ (row 3 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨16, ?_, by decide, by decide⟩
  have hm : 16 ∈ segment (phase 3) 0 24 := by decide +kernel
  change 16 ∈ stretch (phase 3) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high3

theorem high4 (u v : Nat) :
    ∃ q ∈ (row 4 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨15, ?_, by decide, by decide⟩
  have hm : 15 ∈ segment (phase 4) 0 24 := by decide +kernel
  change 15 ∈ stretch (phase 4) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high4

theorem high5 (u v : Nat) :
    ∃ q ∈ (row 5 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  have hm : 10 ∈ segment (phase 5) 0 24 := by decide +kernel
  change 10 ∈ stretch (phase 5) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high5

theorem high6 (u v : Nat) :
    ∃ q ∈ (row 6 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨13, ?_, by decide, by decide⟩
  have hm : 13 ∈ segment (phase 6) 0 24 := by decide +kernel
  change 13 ∈ stretch (phase 6) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high6

theorem high7 (u v : Nat) :
    ∃ q ∈ (row 7 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨15, ?_, by decide, by decide⟩
  have hm : 15 ∈ segment (phase 7) 0 24 := by decide +kernel
  change 15 ∈ stretch (phase 7) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high7

theorem high8 (u v : Nat) :
    ∃ q ∈ (row 8 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  have hm : 10 ∈ segment (phase 8) 0 24 := by decide +kernel
  change 10 ∈ stretch (phase 8) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high8

theorem high9 (u v : Nat) :
    ∃ q ∈ (row 9 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨16, ?_, by decide, by decide⟩
  have hm : 16 ∈ segment (phase 9) 0 24 := by decide +kernel
  change 16 ∈ stretch (phase 9) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high9

theorem high10 (u v : Nat) :
    ∃ q ∈ (row 10 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨14, ?_, by decide, by decide⟩
  have hm : 14 ∈ segment (phase 10) 0 24 := by decide +kernel
  change 14 ∈ stretch (phase 10) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high10

theorem high11 (u v : Nat) :
    ∃ q ∈ (row 11 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨15, ?_, by decide, by decide⟩
  have hm : 15 ∈ segment (phase 11) 0 24 := by decide +kernel
  change 15 ∈ stretch (phase 11) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high11

theorem high12 (u v : Nat) :
    ∃ q ∈ (row 12 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  have hm : 10 ∈ segment (phase 12) 0 24 := by decide +kernel
  change 10 ∈ stretch (phase 12) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high12

theorem high13 (u v : Nat) :
    ∃ q ∈ (row 13 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨12, ?_, by decide, by decide⟩
  have hm : 12 ∈ segment (phase 13) 0 24 := by decide +kernel
  change 12 ∈ stretch (phase 13) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high13

theorem high14 (u v : Nat) :
    ∃ q ∈ (row 14 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨16, ?_, by decide, by decide⟩
  have hm : 16 ∈ segment (phase 14) 0 24 := by decide +kernel
  change 16 ∈ stretch (phase 14) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high14

theorem high15 (u v : Nat) :
    ∃ q ∈ (row 15 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  have hm : 10 ∈ segment (phase 15) 0 24 := by decide +kernel
  change 10 ∈ stretch (phase 15) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high15

theorem high16 (u v : Nat) :
    ∃ q ∈ (row 16 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨13, ?_, by decide, by decide⟩
  have hm : 13 ∈ segment (phase 16) 0 24 := by decide +kernel
  change 13 ∈ stretch (phase 16) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high16
end Fusion196.NeutralNonAlignedTwoWireRelease

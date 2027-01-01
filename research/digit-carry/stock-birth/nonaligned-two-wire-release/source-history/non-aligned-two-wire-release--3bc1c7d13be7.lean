import BlockCutMacro

namespace Fusion196.NonAlignedTwoWireRelease
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase)
open Fusion196.BlockCutMacro
open Fusion196.MultiwallCutMacro (segment)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases : List Phase := [
  ⟨"A:98121?A1:6>999999994=5>999999994<8A13A@A:981",none,";VDM812<TK<DAHMMMMMMMM?G@HMMMMMMMM?FCK1>VUVDM81",1⟩,
  ⟨"890B9337>927;49999999>89:49999999>7;@94;??90B9",some 2,"000:DD00:DD0:D::::::::D::D::::::::D:NDD:NNDD:DD",0⟩,
  ⟨"@B1@976?895?2:99999998B90:99999998@3=9:3<;92@9",some 6,";UL<JM7AI89@I=DMMMMMMMCLM;DMMMMMMMCJ>RND>QEM=JM",1⟩,
  ⟨"7@:86A=<>A>;830999999BA8:10999999B?:7414651<96@",none,"0:ND0:NNNNNND00:::::::ND:D0:::::::NND000000:DD:N",0⟩,
  ⟨"?=1A=?86:@:3A61999999A?B031999999A<1?828<:349>=",none,";TG<VRI8AOUD>K6<::::::VTL03<::::::VF<I82CQD3?:SR",1⟩,
  ⟨"6:59<:>>7884;>7;999997>?934;999997;47>::;447>49",some 8,"0:D::NNND000:ND:DDDDDD:NDD0:DDDDDD:D0:NNND00:D00",0⟩,
  ⟨"=0<952:9?@@939@299999@9;979299999@29?922398?89B",some 16,";G;FM5=ONTUJM>:J=:::::UNEM79=:::::J=:IM2239CIC:W",1⟩,
  ⟨"4432?7316=>6==69<99996721A@;<999969<55<45<A>>B8@",none,"0000:D000:ND:ND::DDDDD000:NNNDDDDD::D0:D0:NNNND:N",0⟩,
  ⟨"8865:?62=79>77>949999=>43?>459999>94;;49;5@::AB=",none,"0000:ND0:D::D0:DD:::::ND0:ND0:::::DD:ND::D:NNNNNN",0⟩,
  ⟨"@@<;1;=56@98??89:99997997;99;999989:33:92<=22@B8",none,";UUQE<PG5AJMCTIC:DMMMM799BPNNEMMMMC:D3>DM=QG2=UL8",1⟩,
  ⟨"7>:53369;=6B><>B00999A@B@92021999BB04640<57649@A",some 16,"0:ND000::ND:NNNND0::::NNNDD000::::ND0000:D000::NN",0⟩,
  ⟨"?91;66=937>A:6:A11999?>B=95043999AA18<814;><99=@",some 14,";IM<E6AGM3BSVDAOK1<:::TSWGM504>:::VK1CF81?PSQNNRU",1⟩,
  ⟨"65;38<:3=:<=977992;995;>=3?547=997@99;;95678304;<",none,"00:D0:ND:NNNDD0000:DDD:NND:D00:DDD:NNNNDD000000:NN",0⟩,
  ⟨"<;27A51872679?>BB5299<3:78:;8?699@=00439;<>@60936",none,";QE2BK518726B:TSWL5=::F>D7COECIA::UG004>:PQSJ60936",1⟩,
  ⟨"3549?=69?98=A5;>B>7<92648?93:><@96;4047=158<=69<9",some 12,"000::ND::DD:ND:NNND:DD000:DD:NNNDD:D000:D00:ND::NN",0⟩,
  ⟨"6:99;7>9:9B7?<3:B9@495<8A:981:6=9>2908?63:A57>950",some 6,"0:NNND:NNNND:ND:NNND00:D:NDD0:D:NND000:D0:ND0:DD00",0⟩,
  ⟨"=1003@9020A@;581B0=9B;4B?19A30>7095B0A:=71?;?89;0",some 12,";G100>JM02;VUE58<L;RNWE?WI<:K3;H709@L;VOG7<TPIC:E;",1⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def cuts : List (Nat × Nat) := [(20,1),(32,1)]
def weights (u v : Nat) (i : Nat) : Nat :=
  if i=20 then u else if i=32 then v else 0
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
  have hm : 17 ∈ segment (phase 0) 0 20 := by decide +kernel
  change 17 ∈ stretch (phase 0) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high0

theorem high1 (u v : Nat) :
    ∃ q ∈ (row 1 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨18, ?_, by decide, by decide⟩
  have hm : 18 ∈ segment (phase 1) 0 20 := by decide +kernel
  change 18 ∈ stretch (phase 1) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high1

theorem high2 (u v : Nat) :
    ∃ q ∈ (row 2 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨16, ?_, by decide, by decide⟩
  have hm : 16 ∈ segment (phase 2) 0 20 := by decide +kernel
  change 16 ∈ stretch (phase 2) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high2

theorem high3 (u v : Nat) :
    ∃ q ∈ (row 3 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨16, ?_, by decide, by decide⟩
  have hm : 16 ∈ segment (phase 3) 0 20 := by decide +kernel
  change 16 ∈ stretch (phase 3) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high3

theorem high4 (u v : Nat) :
    ∃ q ∈ (row 4 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨15, ?_, by decide, by decide⟩
  have hm : 15 ∈ segment (phase 4) 0 20 := by decide +kernel
  change 15 ∈ stretch (phase 4) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high4

theorem high5 (u v : Nat) :
    ∃ q ∈ (row 5 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  have hm : 10 ∈ segment (phase 5) 0 20 := by decide +kernel
  change 10 ∈ stretch (phase 5) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high5

theorem high6 (u v : Nat) :
    ∃ q ∈ (row 6 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨13, ?_, by decide, by decide⟩
  have hm : 13 ∈ segment (phase 6) 0 20 := by decide +kernel
  change 13 ∈ stretch (phase 6) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high6

theorem high7 (u v : Nat) :
    ∃ q ∈ (row 7 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨15, ?_, by decide, by decide⟩
  have hm : 15 ∈ segment (phase 7) 0 20 := by decide +kernel
  change 15 ∈ stretch (phase 7) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high7

theorem high8 (u v : Nat) :
    ∃ q ∈ (row 8 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  have hm : 10 ∈ segment (phase 8) 0 20 := by decide +kernel
  change 10 ∈ stretch (phase 8) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high8

theorem high9 (u v : Nat) :
    ∃ q ∈ (row 9 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨16, ?_, by decide, by decide⟩
  have hm : 16 ∈ segment (phase 9) 0 20 := by decide +kernel
  change 16 ∈ stretch (phase 9) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high9

theorem high10 (u v : Nat) :
    ∃ q ∈ (row 10 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨14, ?_, by decide, by decide⟩
  have hm : 14 ∈ segment (phase 10) 0 20 := by decide +kernel
  change 14 ∈ stretch (phase 10) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high10

theorem high11 (u v : Nat) :
    ∃ q ∈ (row 11 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨15, ?_, by decide, by decide⟩
  have hm : 15 ∈ segment (phase 11) 0 20 := by decide +kernel
  change 15 ∈ stretch (phase 11) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high11

theorem high12 (u v : Nat) :
    ∃ q ∈ (row 12 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨12, ?_, by decide, by decide⟩
  have hm : 12 ∈ segment (phase 12) 0 20 := by decide +kernel
  change 12 ∈ stretch (phase 12) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high12

theorem high13 (u v : Nat) :
    ∃ q ∈ (row 13 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨12, ?_, by decide, by decide⟩
  have hm : 12 ∈ segment (phase 13) 0 20 := by decide +kernel
  change 12 ∈ stretch (phase 13) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high13

theorem high14 (u v : Nat) :
    ∃ q ∈ (row 14 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨15, ?_, by decide, by decide⟩
  have hm : 15 ∈ segment (phase 14) 0 20 := by decide +kernel
  change 15 ∈ stretch (phase 14) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high14

theorem high15 (u v : Nat) :
    ∃ q ∈ (row 15 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  have hm : 10 ∈ segment (phase 15) 0 20 := by decide +kernel
  change 10 ∈ stretch (phase 15) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high15

theorem high16 (u v : Nat) :
    ∃ q ∈ (row 16 u v).pairs, 9<q ∧ q≠11 := by
  refine ⟨13, ?_, by decide, by decide⟩
  have hm : 13 ∈ segment (phase 16) 0 20 := by decide +kernel
  change 13 ∈ stretch (phase 16) 0 (weights u v) cuts
  simp only [cuts, stretch, List.mem_append]
  first | exact Or.inl hm | exact Or.inl (Or.inl hm)
#print axioms high16

end Fusion196.NonAlignedTwoWireRelease

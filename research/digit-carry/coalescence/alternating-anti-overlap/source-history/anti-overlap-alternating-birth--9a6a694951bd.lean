import BlockCutMacro

namespace Fusion196.AntiOverlapAlternatingBirth
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase)
open Fusion196.MultiwallCutMacro (segment)
open Fusion196.BlockCutMacro
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Two genuine alternating 11/7 stock families, true FGFG, with a centered
opposite-nine stock birth. These finite protected stages are not renewal
or Lychrel existence claims. The length-two physical loop is at cut3. -/
def cuts : List (Nat × Nat) := [(3,2)]
def A0 : Phase := ⟨"8;7;7;7",some 2,"0:D:D:D0",0⟩
def A1 : Phase := ⟨"A2@2@2?",some 4,";K=J=J=I",1⟩
def A2 : Phase := ⟨"8:99998:",none,"0:DDDDD:N",0⟩
def A3 : Phase := ⟨"A09999B1",none,";K;::::L1",1⟩
def A4 : Phase := ⟨"88:9998:",some 2,"00:DDDD:D",0⟩
def Arow0 (n : Nat) : Word := word A0 (fun _ => n) cuts
def Arow1 (n : Nat) : Word := word A1 (fun _ => n) cuts
def Arow2 (n : Nat) : Word := word A2 (fun _ => n) cuts
def Arow3 (n : Nat) : Word := word A3 (fun _ => n) cuts
def Arow4 (n : Nat) : Word := word A4 (fun _ => n) cuts
theorem AValid0 : Valid A0 A1 cuts := by decide +kernel
theorem Astep0 (n : Nat) : CompleteStep (Arow0 n) (Arow1 n) :=
  step_of_valid _ _ _ _ AValid0
theorem AValid1 : Valid A1 A2 cuts := by decide +kernel
theorem Astep1 (n : Nat) : CompleteStep (Arow1 n) (Arow2 n) :=
  step_of_valid _ _ _ _ AValid1
theorem AValid2 : Valid A2 A3 cuts := by decide +kernel
theorem Astep2 (n : Nat) : CompleteStep (Arow2 n) (Arow3 n) :=
  step_of_valid _ _ _ _ AValid2
theorem AValid3 : Valid A3 A4 cuts := by decide +kernel
theorem Astep3 (n : Nat) : CompleteStep (Arow3 n) (Arow4 n) :=
  step_of_valid _ _ _ _ AValid3
theorem Ahigh0 (n : Nat) : ∃ q, q ∈ (Arow0 n).pairs ∧ 9 < q := by
  have hm : 11 ∈ segment A0 0 3 := by decide +kernel
  have hp : 11 ∈ (Arow0 n).pairs := by
    simp only [Arow0, word, cuts, stretch, List.mem_append, hm, true_or, or_true]
  exact ⟨11, hp, by decide⟩
theorem Ahigh1 (n : Nat) : ∃ q, q ∈ (Arow1 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  have hm : 17 ∈ segment A1 0 3 := by decide +kernel
  have hp : 17 ∈ (Arow1 n).pairs := by
    simp only [Arow1, word, cuts, stretch, List.mem_append, hm, true_or, or_true]
  exact ⟨17, hp, by decide, by decide⟩
theorem Ahigh2 (n : Nat) : ∃ q, q ∈ (Arow2 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  have hm : 10 ∈ segment A2 0 3 := by decide +kernel
  have hp : 10 ∈ (Arow2 n).pairs := by
    simp only [Arow2, word, cuts, stretch, List.mem_append, hm, true_or, or_true]
  exact ⟨10, hp, by decide, by decide⟩
theorem Ahigh3 (n : Nat) : ∃ q, q ∈ (Arow3 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  have hm : 17 ∈ segment A3 0 3 := by decide +kernel
  have hp : 17 ∈ (Arow3 n).pairs := by
    simp only [Arow3, word, cuts, stretch, List.mem_append, hm, true_or, or_true]
  exact ⟨17, hp, by decide, by decide⟩
theorem Ahigh4 (n : Nat) : ∃ q, q ∈ (Arow4 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  have hm : 10 ∈ segment A4 0 3 := by decide +kernel
  have hp : 10 ∈ (Arow4 n).pairs := by
    simp only [Arow4, word, cuts, stretch, List.mem_append, hm, true_or, or_true]
  exact ⟨10, hp, by decide, by decide⟩
def B0 : Phase := ⟨"8B7;7;0",some 2,"0:D:D:D0",0⟩
def B1 : Phase := ⟨"A@@2@21",some 4,";VUJ=J21",1⟩
def B2 : Phase := ⟨"8?>99935",none,"0:NDDDD00",0⟩
def B3 : Phase := ⟨"A;99997:",none,";VEMMMMBO",1⟩
def B4 : Phase := ⟨"8:1999A8",some 2,"0:D::::D0",0⟩
def Brow0 (n : Nat) : Word := word B0 (fun _ => n) cuts
def Brow1 (n : Nat) : Word := word B1 (fun _ => n) cuts
def Brow2 (n : Nat) : Word := word B2 (fun _ => n) cuts
def Brow3 (n : Nat) : Word := word B3 (fun _ => n) cuts
def Brow4 (n : Nat) : Word := word B4 (fun _ => n) cuts
theorem BValid0 : Valid B0 B1 cuts := by decide +kernel
theorem Bstep0 (n : Nat) : CompleteStep (Brow0 n) (Brow1 n) :=
  step_of_valid _ _ _ _ BValid0
theorem BValid1 : Valid B1 B2 cuts := by decide +kernel
theorem Bstep1 (n : Nat) : CompleteStep (Brow1 n) (Brow2 n) :=
  step_of_valid _ _ _ _ BValid1
theorem BValid2 : Valid B2 B3 cuts := by decide +kernel
theorem Bstep2 (n : Nat) : CompleteStep (Brow2 n) (Brow3 n) :=
  step_of_valid _ _ _ _ BValid2
theorem BValid3 : Valid B3 B4 cuts := by decide +kernel
theorem Bstep3 (n : Nat) : CompleteStep (Brow3 n) (Brow4 n) :=
  step_of_valid _ _ _ _ BValid3
theorem Bhigh0 (n : Nat) : ∃ q, q ∈ (Brow0 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  have hm : 18 ∈ segment B0 0 3 := by decide +kernel
  have hp : 18 ∈ (Brow0 n).pairs := by
    simp only [Brow0, word, cuts, stretch, List.mem_append, hm, true_or, or_true]
  exact ⟨18, hp, by decide, by decide⟩
theorem Bhigh1 (n : Nat) : ∃ q, q ∈ (Brow1 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  have hm : 17 ∈ segment B1 0 3 := by decide +kernel
  have hp : 17 ∈ (Brow1 n).pairs := by
    simp only [Brow1, word, cuts, stretch, List.mem_append, hm, true_or, or_true]
  exact ⟨17, hp, by decide, by decide⟩
theorem Bhigh2 (n : Nat) : ∃ q, q ∈ (Brow2 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  have hm : 15 ∈ segment B2 0 3 := by decide +kernel
  have hp : 15 ∈ (Brow2 n).pairs := by
    simp only [Brow2, word, cuts, stretch, List.mem_append, hm, true_or, or_true]
  exact ⟨15, hp, by decide, by decide⟩
theorem Bhigh3 (n : Nat) : ∃ q, q ∈ (Brow3 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  have hm : 17 ∈ segment B3 0 3 := by decide +kernel
  have hp : 17 ∈ (Brow3 n).pairs := by
    simp only [Brow3, word, cuts, stretch, List.mem_append, hm, true_or, or_true]
  exact ⟨17, hp, by decide, by decide⟩
theorem Bhigh4 (n : Nat) : ∃ q, q ∈ (Brow4 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  have hm : 10 ∈ segment B4 0 3 := by decide +kernel
  have hp : 10 ∈ (Brow4 n).pairs := by
    simp only [Brow4, word, cuts, stretch, List.mem_append, hm, true_or, or_true]
  exact ⟨10, hp, by decide, by decide⟩
def Ashort0 : Phase := ⟨"8;7;7",some 2,"0:D:D0",0⟩
def Ashort1 : Phase := ⟨"A2@2?",some 4,";K=J=I",1⟩
def Ashort2 : Phase := ⟨"8:998:",none,"0:DDD:N",0⟩
def Ashort3 : Phase := ⟨"A099B1",none,";K;::L1",1⟩
def Ashort4 : Phase := ⟨"88:98:",some 2,"00:DD:D",0⟩
def Ashortrow0 (n : Nat) : Word := word Ashort0 (fun _ => n) []
def Ashortrow1 (n : Nat) : Word := word Ashort1 (fun _ => n) []
def Ashortrow2 (n : Nat) : Word := word Ashort2 (fun _ => n) []
def Ashortrow3 (n : Nat) : Word := word Ashort3 (fun _ => n) []
def Ashortrow4 (n : Nat) : Word := word Ashort4 (fun _ => n) []
theorem AshortValid0 : Valid Ashort0 Ashort1 [] := by decide +kernel
theorem Ashortstep0 (n : Nat) : CompleteStep (Ashortrow0 n) (Ashortrow1 n) :=
  step_of_valid _ _ _ _ AshortValid0
theorem AshortValid1 : Valid Ashort1 Ashort2 [] := by decide +kernel
theorem Ashortstep1 (n : Nat) : CompleteStep (Ashortrow1 n) (Ashortrow2 n) :=
  step_of_valid _ _ _ _ AshortValid1
theorem AshortValid2 : Valid Ashort2 Ashort3 [] := by decide +kernel
theorem Ashortstep2 (n : Nat) : CompleteStep (Ashortrow2 n) (Ashortrow3 n) :=
  step_of_valid _ _ _ _ AshortValid2
theorem AshortValid3 : Valid Ashort3 Ashort4 [] := by decide +kernel
theorem Ashortstep3 (n : Nat) : CompleteStep (Ashortrow3 n) (Ashortrow4 n) :=
  step_of_valid _ _ _ _ AshortValid3
theorem Ashorthigh0 (n : Nat) : ∃ q, q ∈ (Ashortrow0 n).pairs ∧ 9 < q := by
  refine ⟨11, ?_, by decide⟩
  change 11 ∈ Fusion196.MultiwallCutMacro.raw Ashort0
  decide +kernel
theorem Ashorthigh1 (n : Nat) : ∃ q, q ∈ (Ashortrow1 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  refine ⟨17, ?_, by decide, by decide⟩
  change 17 ∈ Fusion196.MultiwallCutMacro.raw Ashort1
  decide +kernel
theorem Ashorthigh2 (n : Nat) : ∃ q, q ∈ (Ashortrow2 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  change 10 ∈ Fusion196.MultiwallCutMacro.raw Ashort2
  decide +kernel
theorem Ashorthigh3 (n : Nat) : ∃ q, q ∈ (Ashortrow3 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  refine ⟨17, ?_, by decide, by decide⟩
  change 17 ∈ Fusion196.MultiwallCutMacro.raw Ashort3
  decide +kernel
theorem Ashorthigh4 (n : Nat) : ∃ q, q ∈ (Ashortrow4 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  change 10 ∈ Fusion196.MultiwallCutMacro.raw Ashort4
  decide +kernel
def Bshort0 : Phase := ⟨"8B7;0",some 2,"0:D:D0",0⟩
def Bshort1 : Phase := ⟨"A@@21",some 4,";VUJ21",1⟩
def Bshort2 : Phase := ⟨"8?>935",none,"0:NDD00",0⟩
def Bshort3 : Phase := ⟨"A;997:",none,";VEMMBO",1⟩
def Bshort4 : Phase := ⟨"8:19A8",some 2,"0:D::D0",0⟩
def Bshortrow0 (n : Nat) : Word := word Bshort0 (fun _ => n) []
def Bshortrow1 (n : Nat) : Word := word Bshort1 (fun _ => n) []
def Bshortrow2 (n : Nat) : Word := word Bshort2 (fun _ => n) []
def Bshortrow3 (n : Nat) : Word := word Bshort3 (fun _ => n) []
def Bshortrow4 (n : Nat) : Word := word Bshort4 (fun _ => n) []
theorem BshortValid0 : Valid Bshort0 Bshort1 [] := by decide +kernel
theorem Bshortstep0 (n : Nat) : CompleteStep (Bshortrow0 n) (Bshortrow1 n) :=
  step_of_valid _ _ _ _ BshortValid0
theorem BshortValid1 : Valid Bshort1 Bshort2 [] := by decide +kernel
theorem Bshortstep1 (n : Nat) : CompleteStep (Bshortrow1 n) (Bshortrow2 n) :=
  step_of_valid _ _ _ _ BshortValid1
theorem BshortValid2 : Valid Bshort2 Bshort3 [] := by decide +kernel
theorem Bshortstep2 (n : Nat) : CompleteStep (Bshortrow2 n) (Bshortrow3 n) :=
  step_of_valid _ _ _ _ BshortValid2
theorem BshortValid3 : Valid Bshort3 Bshort4 [] := by decide +kernel
theorem Bshortstep3 (n : Nat) : CompleteStep (Bshortrow3 n) (Bshortrow4 n) :=
  step_of_valid _ _ _ _ BshortValid3
theorem Bshorthigh0 (n : Nat) : ∃ q, q ∈ (Bshortrow0 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  refine ⟨18, ?_, by decide, by decide⟩
  change 18 ∈ Fusion196.MultiwallCutMacro.raw Bshort0
  decide +kernel
theorem Bshorthigh1 (n : Nat) : ∃ q, q ∈ (Bshortrow1 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  refine ⟨17, ?_, by decide, by decide⟩
  change 17 ∈ Fusion196.MultiwallCutMacro.raw Bshort1
  decide +kernel
theorem Bshorthigh2 (n : Nat) : ∃ q, q ∈ (Bshortrow2 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  refine ⟨15, ?_, by decide, by decide⟩
  change 15 ∈ Fusion196.MultiwallCutMacro.raw Bshort2
  decide +kernel
theorem Bshorthigh3 (n : Nat) : ∃ q, q ∈ (Bshortrow3 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  refine ⟨17, ?_, by decide, by decide⟩
  change 17 ∈ Fusion196.MultiwallCutMacro.raw Bshort3
  decide +kernel
theorem Bshorthigh4 (n : Nat) : ∃ q, q ∈ (Bshortrow4 n).pairs ∧ 9 < q ∧ q ≠ 11 := by
  refine ⟨10, ?_, by decide, by decide⟩
  change 10 ∈ Fusion196.MultiwallCutMacro.raw Bshort4
  decide +kernel
#print axioms Astep0
#print axioms Astep1
#print axioms Astep2
#print axioms Astep3
#print axioms Ahigh0
#print axioms Ahigh1
#print axioms Ahigh2
#print axioms Ahigh3
#print axioms Ahigh4
#print axioms Bstep0
#print axioms Bstep1
#print axioms Bstep2
#print axioms Bstep3
#print axioms Bhigh0
#print axioms Bhigh1
#print axioms Bhigh2
#print axioms Bhigh3
#print axioms Bhigh4
#print axioms Ashortstep0
#print axioms Ashortstep1
#print axioms Ashortstep2
#print axioms Ashortstep3
#print axioms Ashorthigh0
#print axioms Ashorthigh1
#print axioms Ashorthigh2
#print axioms Ashorthigh3
#print axioms Ashorthigh4
#print axioms Bshortstep0
#print axioms Bshortstep1
#print axioms Bshortstep2
#print axioms Bshortstep3
#print axioms Bshorthigh0
#print axioms Bshorthigh1
#print axioms Bshorthigh2
#print axioms Bshorthigh3
#print axioms Bshorthigh4
end Fusion196.AntiOverlapAlternatingBirth

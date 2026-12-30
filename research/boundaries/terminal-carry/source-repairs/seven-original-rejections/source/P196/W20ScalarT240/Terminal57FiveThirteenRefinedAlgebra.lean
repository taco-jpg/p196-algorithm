import P196.W20ScalarT240.Terminal57FiveHighMiddleAlgebra

namespace W20ScalarT240.Terminal57FiveThirteenRefined
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SourcePairs (x a v : Nat) : Prop :=
  (x,a,v)∈[(4,0,15),(4,1,7),(5,0,8),(6,0,10),(6,1,11),(7,0,12),(8,1,15),(9,0,15)]

private noncomputable instance (x a v : Nat) : Decidable (SourcePairs x a v) := by
  unfold SourcePairs
  infer_instance

private def Gate (x : Fin 19) (a b : Fin 2) : Prop :=
  3≤x.val → (x.val+a.val)/10=0 →
  (Terminal57FiveHighFifth.row59 13 x a b).getD 4 0∈[7,8,10,11,12,15] →
  SourcePairs x.val a.val ((Terminal57FiveHighFifth.row59 13 x a b).getD 4 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b : Fin 2) : Decidable (Gate x a b) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ x : Fin 19, ∀ a b : Fin 2, Gate x a b := by
  decide +kernel

theorem source_certificate (x : Fin 19) (a b : Fin 2)
    (lower : 3≤x.val) (cut : (x.val+a.val)/10=0)
    (middle : (Terminal57FiveHighFifth.row59 13 x a b).getD 4 0∈[7,8,10,11,12,15]) :
    SourcePairs x.val a.val ((Terminal57FiveHighFifth.row59 13 x a b).getD 4 0) :=
  checked x a b lower cut middle

theorem middle_values (v : Nat) (lower : 7≤v) (hne : v≠13)
    (h : v∈[5,6,7,8,10,11,12,13,15]) : v∈[7,8,10,11,12,15] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega

theorem source_bounds (x a v : Nat) (h : SourcePairs x a v) :
    4≤x ∧ x≤9 ∧ (x=7 → a=0) ∧ (x=8 → a=1) ∧ (x=9 → a=0) := by
  simp only [SourcePairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

def JointSelection (x a v c z r : Nat) : Prop :=
  (x,a,v,c,z,r)∈[
    (4,0,15,0,12,10),(4,0,15,1,12,11),(4,1,7,1,11,14),
    (5,0,8,0,11,15),(6,0,10,1,12,10),(6,1,11,0,12,11),
    (7,0,12,1,12,14),(8,1,15,0,12,10),(8,1,15,1,12,11),
    (9,0,15,0,12,10),(9,0,15,1,12,11)]

theorem joined_selection (x a v c z r : Nat) (first : SourcePairs x a v)
    (later : Terminal57FiveHighMiddle.Selection v c z r) : JointSelection x a v c z r := by
  simp only [SourcePairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at first
  rcases first with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    simpa [Terminal57FiveHighMiddle.Selection,JointSelection] using later

#print axioms source_certificate
#print axioms middle_values
#print axioms source_bounds
#print axioms joined_selection
end W20ScalarT240.Terminal57FiveThirteenRefined

import P196.W20ScalarT240.Terminal56SixProfileAlgebra
import P196.W20ScalarT240.Terminal57SevenFourthFifthAlgebra

namespace W20ScalarT240.Terminal56SixSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row57 (i : Fin 2) (y : Fin 19) (g : Fin 2) : List Nat :=
  (step 56 [14,12,6,10,6+9*i.val,y.val] g.val).take 5

private def Arm0 (y h a : Nat) (q57 : List Nat) : Prop :=
  ((y=3 ∧ h=0) ∨ (y=12 ∧ h=1)) ∧ a=1 ∧ q57=[8,9,7,7,9]
private def Arm1 (y h a : Nat) (q57 : List Nat) : Prop :=
  ((y=4 ∧ h=0) ∨ (y=13 ∧ h=1)) ∧ a=0 ∧ q57=[8,9,7,7,10]
private def Arm2 (y h a : Nat) (q57 : List Nat) : Prop :=
  ((y=8 ∧ h=0) ∨ (y=17 ∧ h=1)) ∧ a=1 ∧ q57=[8,9,7,7,14]

/-- The source56 fifth and sixth cuts and the destination57 fifth cut are
distinct. The exact destination prefix remains in every arm. -/
def Profile (y h a : Nat) (q57 : List Nat) : Prop :=
  Arm0 y h a q57 ∨ Arm1 y h a q57 ∨ Arm2 y h a q57

set_option synthInstance.maxSize 4096 in
private noncomputable instance (y h a : Nat) (q57 : List Nat) :
    Decidable (Arm0 y h a q57) := by unfold Arm0; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (y h a : Nat) (q57 : List Nat) :
    Decidable (Arm1 y h a q57) := by unfold Arm1; infer_instance
set_option synthInstance.maxSize 4096 in
private noncomputable instance (y h a : Nat) (q57 : List Nat) :
    Decidable (Arm2 y h a q57) := by unfold Arm2; infer_instance
private noncomputable instance (y h a : Nat) (q57 : List Nat) :
    Decidable (Profile y h a q57) := by unfold Profile; infer_instance

private def Gate (i : Fin 2) (y : Fin 19) (g a : Fin 2) : Prop :=
  ((row57 i y g).getD 4 0,a.val)∈[(9,1),(10,0),(14,1)] →
  Profile y.val ((y.val+g.val)/10) a.val (row57 i y g)

private noncomputable instance (i : Fin 2) (y : Fin 19) (g a : Fin 2) :
    Decidable (Gate i y g a) := by unfold Gate; infer_instance

/-- One new sixth-column implication, with 152 bounded inputs. -/
private theorem checked : ∀ i : Fin 2, ∀ y : Fin 19, ∀ g a : Fin 2,
    Gate i y g a := by
  decide +kernel

theorem certificate (i : Fin 2) (y : Fin 19) (g a : Fin 2)
    (selected : ((row57 i y g).getD 4 0,a.val)∈[(9,1),(10,0),(14,1)]) :
    Profile y.val ((y.val+g.val)/10) a.val (row57 i y g) :=
  checked i y g a selected

/-- Structural projection of the accepted fifth56 profile. -/
theorem source_seven (w x d a : Nat) (q57 : List Nat)
    (p : Terminal56SixProfile.FifthProfile w x d a q57) (hx : x=6 ∨ x=15) :
    q57=[8,9,7,7] := by
  have selected := p.2
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  rcases selected with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals simp_all

theorem profile_triples (y h a : Nat) (q57 : List Nat)
    (p : Profile y h a q57) :
    (y,h,a)∈[(3,0,1),(12,1,1),(4,0,0),(13,1,0),(8,0,1),(17,1,1)] := by
  rcases p with p | p | p
  all_goals
    have ha := p.2.1
    rcases p.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals rw [ha] <;> decide

theorem profile_values (y h a : Nat) (q57 : List Nat)
    (p : Profile y h a q57) : y∈[3,4,8,12,13,17] := by
  rcases p with p | p | p
  all_goals
    rcases p.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩
    all_goals decide

theorem profile_eight (y h a : Nat) (q57 : List Nat)
    (p : Profile y h a q57) (hy : y=8) :
    a=1 ∧ q57=[8,9,7,7,14] := by
  rcases p with p | p | p
  · rcases p.1 with ⟨yy,_⟩ | ⟨yy,_⟩ <;> omega
  · rcases p.1 with ⟨yy,_⟩ | ⟨yy,_⟩ <;> omega
  · exact p.2

/-- The physical width6 base160 continuation; no caps witness is asserted. -/
theorem physical_width_six_rows :
    (step 57 [8,9,7,7,14,16] 1).take 6=[16,18,14,15,9,14] ∧
    (step 58 [16,18,14,15,9,14] 1).take 6=[15,16,14,11,6,5] := by
  decide +kernel

#print axioms certificate
#print axioms source_seven
#print axioms profile_triples
#print axioms profile_values
#print axioms profile_eight
#print axioms physical_width_six_rows
end W20ScalarT240.Terminal56SixSixth

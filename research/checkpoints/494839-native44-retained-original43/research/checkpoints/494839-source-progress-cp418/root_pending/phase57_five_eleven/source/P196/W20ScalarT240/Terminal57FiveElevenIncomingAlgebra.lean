import P196.W20ScalarT240.Terminal55SevenFifthAlgebra
import P196.W20ScalarT240.Terminal57FiveNineReturnAlgebra

namespace W20ScalarT240.Terminal57FiveElevenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row56 (m : Nat) (y z : Fin 19) (a : Fin 2) : List Nat :=
  (step 55 [7,6,7,m,y.val,z.val] a.val).take 6
def row57 (m : Nat) (y z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 56 (row56 m y z a) b.val).take 5

def Selection (m y z a u : Nat) : Prop :=
  (m=9 ∧ y=10 ∧
    ((z=11 ∧ a=0 ∧ u=3) ∨ (z=15 ∧ a=1 ∧ u=12))) ∨
  (m=14 ∧ y=10 ∧
    ((z=1 ∧ a=0 ∧ u=3) ∨ (z=5 ∧ a=1 ∧ u=12)))

private def Gate (m : Nat) (y z : Fin 19) (a b : Fin 2) : Prop :=
  (row56 m y z a).take 5=[14,12,15,9,1] →
  ((row57 m y z a b).getD 4 0=0 ∨ (row57 m y z a b).getD 4 0=4) →
  Selection m y.val z.val a.val ((row56 m y z a).getD 5 0) ∧
    row57 m y z a b=[8,9,5,11,4]

set_option synthInstance.maxSize 4096 in
private noncomputable instance (m : Nat) (y z : Fin 19) (a b : Fin 2) :
    Decidable (Gate m y z a b) := by
  unfold Gate Selection
  infer_instance

private theorem nine_gate : ∀ y z : Fin 19, ∀ a b : Fin 2,
    Gate 9 y z a b := by
  decide +kernel

private theorem fourteen_gate : ∀ y z : Fin 19, ∀ a b : Fin 2,
    Gate 14 y z a b := by
  decide +kernel

/-- Only the actual incoming55 and outgoing56 prefix equalities are used.
The two actual high cuts at depth6 remain independently quantified. -/
theorem certificate (m : Nat) (y z : Fin 19) (a b : Fin 2)
    (hm : m=9 ∨ m=14)
    (h56 : (row56 m y z a).take 5=[14,12,15,9,1])
    (h57 : (row57 m y z a b).getD 4 0=0 ∨
      (row57 m y z a b).getD 4 0=4) :
    Selection m y.val z.val a.val ((row56 m y z a).getD 5 0) ∧
      row57 m y z a b=[8,9,5,11,4] := by
  rcases hm with rfl | rfl
  · exact nine_gate y z a b h56 h57
  · exact fourteen_gate y z a b h56 h57

theorem source_values (m y z a u : Nat) (h : Selection m y z a u) :
    y=10 ∧ (u=3 ∨ u=12) ∧
      ((m=9 ∧ z∈[11,15]) ∨ (m=14 ∧ z∈[1,5])) := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega

theorem one_forces_cut_zero (m y z a u : Nat)
    (h : Selection m y z a u) (hz : z=1) :
    m=14 ∧ a=0 ∧ u=3 := by
  simp only [Selection] at h
  omega

#print axioms certificate
#print axioms source_values
#print axioms one_forces_cut_zero
end W20ScalarT240.Terminal57FiveElevenIncoming

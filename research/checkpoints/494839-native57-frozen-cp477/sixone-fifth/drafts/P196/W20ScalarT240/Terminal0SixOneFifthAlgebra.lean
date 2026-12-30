import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal0SixOneFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def fourth1 (z a : Nat) : Nat := z%10+1+(z+a)/10
def fourth2 (y b : Nat) : Nat := 2*y+b

/-- Six correlated fibres; the source carry remains a distinct witness. -/
def SourcePort (z y p b : Nat) : Prop :=
  ((z=1 ∨ z=10) ∧ y=2 ∧ p=4 ∧ b=0) ∨
  ((z=1 ∨ z=10) ∧ y=2 ∧ p=5 ∧ b=1) ∨
  ((z=2 ∨ z=11) ∧ y=3 ∧ p=6 ∧ b=0) ∨
  ((z=5 ∨ z=14) ∧ y=6 ∧ p=13 ∧ b=1) ∨
  ((z=6 ∨ z=15) ∧ y=7 ∧ p=14 ∧ b=0) ∨
  ((z=6 ∨ z=15) ∧ y=7 ∧ p=15 ∧ b=1)

private instance (z y p b : Nat) : Decidable (SourcePort z y p b) := by
  unfold SourcePort
  infer_instance

theorem image0 : ∀ (z : Fin 19) (a : Fin 2),
    (step 0 [17,3,6,1,z.val] a.val).take 4=
      [11,9,7,fourth1 z.val a.val] := by decide

theorem image1 : ∀ (y : Fin 19) (b : Fin 2),
    (y.val+b.val)/10=0 →
    (step 1 [11,9,7,y.val] b.val).take 4=
      [3,9,15,fourth2 y.val b.val] := by decide

private theorem finite_port : ∀ (z : Fin 19) (a b : Fin 2),
    (fourth1 z.val a.val+b.val)/10=0 →
    fourth2 (fourth1 z.val a.val) b.val ∈ [4,5,6,13,14,15] →
    SourcePort z.val (fourth1 z.val a.val)
      (fourth2 (fourth1 z.val a.val) b.val) b.val := by decide

theorem selected (z a b : Nat) (hz : z≤18) (ha : a≤1) (hb : b≤1)
    (gate : (fourth1 z a+b)/10=0)
    (choice : fourth2 (fourth1 z a) b ∈ [4,5,6,13,14,15]) :
    SourcePort z (fourth1 z a) (fourth2 (fourth1 z a) b) b := by
  exact finite_port ⟨z,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ gate choice

theorem source_values (z y p b : Nat) (h : SourcePort z y p b) :
    z ∈ [1,2,5,6,10,11,14,15] := by
  rcases h with h | h | h | h | h | h <;>
  rcases h.1 with rfl | rfl <;> simp

theorem phase1_values (z y p b : Nat) (h : SourcePort z y p b) :
    y ∈ [2,3,6,7] := by
  rcases h with h | h | h | h | h | h <;>
  rcases h with ⟨_,rfl,_,_⟩ <;> simp

#print axioms image0
#print axioms image1
#print axioms selected
#print axioms source_values
#print axioms phase1_values
end W20ScalarT240.Terminal0SixOneFifth

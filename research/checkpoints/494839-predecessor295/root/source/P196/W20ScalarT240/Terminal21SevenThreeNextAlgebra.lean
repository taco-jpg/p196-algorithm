import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal21SevenThreeNext
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,7,3,9,w.val] a.val).take 7
def row23 (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (row22 w a) b.val).take 7
def row24 (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (row23 w a b) c.val).take 7
def row25 (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (row24 w a b c) d.val).take 6

/-- The four source cases keep the inlet at21, the independent inlet at23,
the next inlet at25, and the actual sixth carry at24 correlated. -/
def Selection (w a c e v h : Nat) : Prop :=
  (w=15 ∧ a=1 ∧ v=9+c ∧ (c=0 → e=1) ∧ h=0) ∨
  (w=16 ∧ v=11+2*a+c ∧ h=0) ∨
  (w=17 ∧ a=1 ∧ c=1 ∧ e=1 ∧ v=9 ∧ h=1) ∨
  (w=18 ∧ v=10+2*a+c ∧ h=1)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (w a c e v h : Nat) :
    Decidable (Selection w a c e v h) := by
  unfold Selection
  infer_instance

private def Gate (w : Fin 19) (a b c d e : Fin 2) : Prop :=
  (w.val+a.val)/10=1 →
  ((row22 w a).getD 6 0+b.val)/10=1 →
  ((row23 w a b).getD 6 0+c.val)/10=0 →
  ((row25 w a b c d).getD 5 0+e.val)/10=1 →
  Selection w.val a.val c.val e.val
    ((row25 w a b c d).getD 5 0)
    (((row24 w a b c).getD 6 0+d.val)/10)

private noncomputable instance (w : Fin 19) (a b c d e : Fin 2) :
    Decidable (Gate w a b c d e) := by
  unfold Gate
  infer_instance

private theorem finite_certificate : ∀ w : Fin 19, ∀ a b c d e : Fin 2,
    Gate w a b c d e := by
  decide +kernel

theorem certificate (w : Fin 19) (a b c d e : Fin 2)
    (gate21 : (w.val+a.val)/10=1)
    (gate22 : ((row22 w a).getD 6 0+b.val)/10=1)
    (gate23 : ((row23 w a b).getD 6 0+c.val)/10=0)
    (gate25 : ((row25 w a b c d).getD 5 0+e.val)/10=1) :
    Selection w.val a.val c.val e.val
      ((row25 w a b c d).getD 5 0)
      (((row24 w a b c).getD 6 0+d.val)/10) :=
  finite_certificate w a b c d e gate21 gate22 gate23 gate25

theorem selection_source (w a c e v h : Nat)
    (p : Selection w a c e v h) :
    (w=15 ∧ a=1) ∨ w=16 ∨ (w=17 ∧ a=1 ∧ c=1 ∧ e=1) ∨ w=18 := by
  rcases p with p | p | p | p
  · exact Or.inl ⟨p.1,p.2.1⟩
  · exact Or.inr (Or.inl p.1)
  · exact Or.inr (Or.inr (Or.inl ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr p.1))

theorem selection_value (w e v h : Nat) (a c : Fin 2)
    (p : Selection w a.val c.val e v h) : 9≤v ∧ v≤14 := by
  have ha := a.isLt
  have hc := c.isLt
  rcases p with p | p | p | p <;> omega

#print axioms certificate
#print axioms selection_source
#print axioms selection_value
end W20ScalarT240.Terminal21SevenThreeNext

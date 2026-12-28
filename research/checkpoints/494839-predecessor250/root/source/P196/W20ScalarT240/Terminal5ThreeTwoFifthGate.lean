import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! New fifth-coordinate certificate for phase5 [7,10,3,2,z]. -/
namespace W20ScalarT240.Terminal5ThreeTwoFifth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row6 (z : Nat) (a : Fin 2) : List Nat :=
  (step 5 [7,10,3,2,z] a.val).take 5
def row7 (z : Nat) (a b : Fin 2) : List Nat :=
  (step 6 (row6 z a) b.val).take 5
def row8 (z : Nat) (a b c : Fin 2) : List Nat :=
  (step 7 (row7 z a b) c.val).take 5
def row9 (z : Nat) (a b c d : Fin 2) : List Nat :=
  (step 8 (row8 z a b c) d.val).take 4
def row10 (z : Nat) (a b c d e : Fin 2) : List Nat :=
  (step 9 (row9 z a b c d) e.val).take 4
def row11 (z : Nat) (a b c d e f : Fin 2) : List Nat :=
  (step 10 (row10 z a b c d e) f.val).take 4
def cut3 (q : List Nat) (g : Fin 2) : Nat := (q.getD 3 0+g.val)/10
def compatible (q : List Nat) (g : Fin 2) : Prop :=
  (q.getD 1 0=2 ∧ (q.getD 2 0+cut3 q g)/10=1) ∨
  (q.getD 1 0=7 ∧ (q.getD 2 0+cut3 q g)/10=0)
instance compatibleDecidable (q : List Nat) (g : Fin 2) : Decidable (compatible q g) := by
  unfold compatible
  infer_instance

theorem selected_fifth_certificate :
    ∀ z : Fin 19, (z.val=1 ∨ z.val=2 ∨ z.val=10 ∨ z.val=11) →
    ∀ a b c d e f g : Fin 2,
      (row11 z.val a b c d e f).take 2 =
        [1,(row11 z.val a b c d e f).getD 1 0] ∧
      (row11 z.val a b c d e f).getD 1 0 ≤ 18 ∧
      (headDigit (row10 z.val a b c d e)=11 →
        compatible (row11 z.val a b c d e f) g →
        ((row11 z.val a b c d e f).getD 1 0=2 →
          10≤(row11 z.val a b c d e f).getD 2 0) →
        False) := by
  decide

#print axioms selected_fifth_certificate
end W20ScalarT240.Terminal5ThreeTwoFifth

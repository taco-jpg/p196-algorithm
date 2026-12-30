import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! A new finite kernel certificate for fourth3/5/7/10 only.
The seven suffix bits are independent. No physical-row existence is asserted. -/
namespace W20ScalarT240.Terminal5ThreeFourthGate
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row6 (n : Nat) (a : Fin 2) : List Nat :=
  (step 5 [7,10,3,n] a.val).take 4
def row7 (n : Nat) (a b : Fin 2) : List Nat :=
  (step 6 (row6 n a) b.val).take 4
def row8 (n : Nat) (a b c : Fin 2) : List Nat :=
  (step 7 (row7 n a b) c.val).take 4
def row9 (n : Nat) (a b c d : Fin 2) : List Nat :=
  (step 8 (row8 n a b c) d.val).take 3
def row10 (n : Nat) (a b c d e : Fin 2) : List Nat :=
  (step 9 (row9 n a b c d) e.val).take 3
def row11 (n : Nat) (a b c d e f : Fin 2) : List Nat :=
  (step 10 (row10 n a b c d e) f.val).take 3

def compatible (q : List Nat) (g : Fin 2) : Prop :=
  (q.getD 1 0=2 ∧ (q.getD 2 0+g.val)/10=1) ∨
  (q.getD 1 0=7 ∧ (q.getD 2 0+g.val)/10=0)

instance compatibleDecidable (q : List Nat) (g : Fin 2) :
    Decidable (compatible q g) := by
  unfold compatible
  infer_instance

theorem selected_fourth_certificate :
    ∀ n : Fin 19, (n.val=3 ∨ n.val=5 ∨ n.val=7 ∨ n.val=10) →
    ∀ a b c d e f g : Fin 2,
      (row11 n.val a b c d e f).take 2=
        [1,(row11 n.val a b c d e f).getD 1 0] ∧
      (row11 n.val a b c d e f).getD 1 0≤18 ∧
      (headDigit (row10 n.val a b c d e)=11 →
        ¬compatible (row11 n.val a b c d e f) g) := by
  decide

#print axioms selected_fourth_certificate
end W20ScalarT240.Terminal5ThreeFourthGate

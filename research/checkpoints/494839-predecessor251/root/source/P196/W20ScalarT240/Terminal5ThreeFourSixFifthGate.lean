import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal5ThreeFourSixFifth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

def row6 (d z : Nat) (a : Fin 2) : List Nat :=
  (step 5 [7,10,3,d,z] a.val).take 5
def row7 (d z : Nat) (a b : Fin 2) : List Nat :=
  (step 6 (row6 d z a) b.val).take 5
def row8 (d z : Nat) (a b c : Fin 2) : List Nat :=
  (step 7 (row7 d z a b) c.val).take 5
def row9 (d z : Nat) (a b c e : Fin 2) : List Nat :=
  (step 8 (row8 d z a b c) e.val).take 4
def row10 (d z : Nat) (a b c e f : Fin 2) : List Nat :=
  (step 9 (row9 d z a b c e) f.val).take 4
def row11 (d z : Nat) (a b c e f g : Fin 2) : List Nat :=
  (step 10 (row10 d z a b c e f) g.val).take 4
def cut3 (q : List Nat) (h : Fin 2) : Nat := (q.getD 3 0+h.val)/10
def compatible (q : List Nat) (h : Fin 2) : Prop :=
  (q.getD 1 0=2 ∧ (q.getD 2 0+cut3 q h)/10=1) ∨
  (q.getD 1 0=7 ∧ (q.getD 2 0+cut3 q h)/10=0)
instance compatibleDecidable (q : List Nat) (h : Fin 2) : Decidable (compatible q h) := by
  unfold compatible
  infer_instance
def selected (d z : Nat) : Prop :=
  (d=4 ∧ (z=3 ∨ z=4 ∨ z=10 ∨ z=11 ∨ z=12 ∨ z=13)) ∨
  (d=6 ∧ (z=5 ∨ z=6 ∨ z=15))
instance selectedDecidable (d z : Nat) : Decidable (selected d z) := by
  unfold selected
  infer_instance

theorem selected_fifth_certificate :
    ∀ d : Fin 7, ∀ z : Fin 19, selected d.val z.val →
    ∀ a b c e f g h : Fin 2,
      (row11 d.val z.val a b c e f g).getD 1 0 ≤ 18 ∧
      (headDigit (row11 d.val z.val a b c e f g)=1 →
        (row11 d.val z.val a b c e f g).take 2=
          [1,(row11 d.val z.val a b c e f g).getD 1 0]) ∧
      (headDigit (row6 d.val z.val a)=15 →
        headDigit (row7 d.val z.val a b)=10 →
        headDigit (row8 d.val z.val a b c)=1 →
        headDigit (row9 d.val z.val a b c e)=5 →
        headDigit (row10 d.val z.val a b c e f)=11 →
        headDigit (row11 d.val z.val a b c e f g)=1 →
        compatible (row11 d.val z.val a b c e f g) h →
        ((row11 d.val z.val a b c e f g).getD 1 0=2 →
          10≤(row11 d.val z.val a b c e f g).getD 2 0) →
        ((row11 d.val z.val a b c e f g).getD 1 0=2 →
          (row11 d.val z.val a b c e f g).getD 2 0=10 →
          cut3 (row11 d.val z.val a b c e f g) h=1) → False) := by
  decide

#print axioms selected_fifth_certificate
end W20ScalarT240.Terminal5ThreeFourSixFifth

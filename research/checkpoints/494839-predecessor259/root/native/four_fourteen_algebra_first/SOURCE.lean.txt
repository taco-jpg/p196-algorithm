import P196.W20ScalarT240.Terminal9FourNineSmallAlgebra

namespace W20ScalarT240.Terminal9FourFourteenSmall
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The carry projection required from the separate actual phase17 supplier. -/
def Selection (k c : Nat) : Prop :=
  (k=0 ∧ c=1) ∨ (k=2 ∧ c=1) ∨ (k=5 ∧ c=0) ∨ (k=7 ∧ c=0)

def row10 (p : Fin 19) (a : Fin 2) : List Nat :=
  (step 9 [5,12,14,14,p.val] a.val).take 5
def row11 (p : Fin 19) (a b : Fin 2) : List Nat :=
  (step 10 (row10 p a) b.val).take 5
def row12 (p : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 11 (row11 p a b) c.val).take 5
def row13 (p : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 12 (row12 p a b c) d.val).take 4
def row14 (p : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 13 (row13 p a b c d) e.val).take 4
def row15 (p : Fin 19) (a b c d e f : Fin 2) : List Nat :=
  (step 14 (row14 p a b c d e) f.val).take 4
def row16 (p : Fin 19) (a b c d e f g : Fin 2) : List Nat :=
  (step 15 (row15 p a b c d e f) g.val).take 4
def row17 (p : Fin 19) (a b c d e f g h : Fin 2) : List Nat :=
  (step 16 (row16 p a b c d e f g) h.val).take 3

def FourteenGate (p : Fin 19) (a b c d e f g h i : Fin 2) : Prop :=
  Terminal9FourNineSmall.highTwo (row11 p a b) 3 c.val=0 →
  Terminal9FourNineSmall.highTwo (row13 p a b c d) 2 e.val=0 →
  Terminal9FourNineSmall.highTwo (row15 p a b c d e f) 2 g.val=1 →
  Selection ((row17 p a b c d e f g h).getD 1 0)
    (((row17 p a b c d e f g h).getD 2 0+i.val)/10) → False
noncomputable instance (p : Fin 19) (a b c d e f g h i : Fin 2) :
    Decidable (FourteenGate p a b c d e f g h i) := by
  unfold FourteenGate Selection
  infer_instance

theorem at_8 : ∀ a b c d e f g h i : Fin 2, FourteenGate 8 a b c d e f g h i := by decide
theorem at_9 : ∀ a b c d e f g h i : Fin 2, FourteenGate 9 a b c d e f g h i := by decide
theorem at_10 : ∀ a b c d e f g h i : Fin 2, FourteenGate 10 a b c d e f g h i := by decide

theorem fourteen_certificate (p : Fin 19) (a b c d e f g h i : Fin 2)
    (hp : p.val=8 ∨ p.val=9 ∨ p.val=10) : FourteenGate p a b c d e f g h i := by
  rcases hp with hp | hp | hp
  · have eq : p=(8 : Fin 19) := Fin.ext hp
    subst p
    exact at_8 a b c d e f g h i
  · have eq : p=(9 : Fin 19) := Fin.ext hp
    subst p
    exact at_9 a b c d e f g h i
  · have eq : p=(10 : Fin 19) := Fin.ext hp
    subst p
    exact at_10 a b c d e f g h i

#print axioms at_8
#print axioms at_9
#print axioms at_10
#print axioms fourteen_certificate
end W20ScalarT240.Terminal9FourFourteenSmall

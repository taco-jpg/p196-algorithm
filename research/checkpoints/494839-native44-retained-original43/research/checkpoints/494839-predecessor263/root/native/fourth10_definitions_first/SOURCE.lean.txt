import P196.W20ScalarT240.Terminal9FourFourteenSmallAlgebra

namespace W20ScalarT240.Terminal9FourTenProfile
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row10 (p : Fin 19) (a : Fin 2) : List Nat :=
  (step 9 [5,12,14,10,p.val] a.val).take 5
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

def TenResult (p a : Nat) : Prop :=
  ((p=1 ∨ p=3 ∨ p=15) ∧ a=1) ∨
  ((p=4 ∨ p=6 ∨ p=9 ∨ p=11) ∧ a=0) ∨ p=8

def TenGate (p : Fin 19) (a b c d e f g h i : Fin 2) : Prop :=
  Terminal9FourNineSmall.highTwo (row11 p a b) 3 c.val=0 →
  Terminal9FourNineSmall.highTwo (row13 p a b c d) 2 e.val=0 →
  Terminal9FourNineSmall.highTwo (row15 p a b c d e f) 2 g.val=1 →
  Terminal9FourFourteenSmall.Selection ((row17 p a b c d e f g h).getD 1 0)
    (((row17 p a b c d e f g h).getD 2 0+i.val)/10) → TenResult p.val a.val

noncomputable instance (p : Fin 19) (a b c d e f g h i : Fin 2) :
    Decidable (TenGate p a b c d e f g h i) := by
  unfold TenGate TenResult Terminal9FourFourteenSmall.Selection
  infer_instance

#print axioms TenResult
#print axioms TenGate
end W20ScalarT240.Terminal9FourTenProfile

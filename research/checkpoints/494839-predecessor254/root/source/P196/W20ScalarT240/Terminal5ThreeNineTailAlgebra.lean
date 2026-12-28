import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal5ThreeNineTail
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row6 (a : Fin 2) : List Nat := (step 5 [7,10,3,9] a.val).take 4
def row7 (a b : Fin 2) : List Nat := (step 6 (row6 a) b.val).take 4
def row8 (a b c : Fin 2) : List Nat := (step 7 (row7 a b) c.val).take 4
def row9 (a b c d : Fin 2) : List Nat := (step 8 (row8 a b c) d.val).take 3
def row10 (a b c d e : Fin 2) : List Nat := (step 9 (row9 a b c d) e.val).take 3
def row11 (a b c d e f : Fin 2) : List Nat := (step 10 (row10 a b c d e) f.val).take 3

def SixProfile (a b c d e f : Fin 2) : Prop :=
  b.val=0 ∧ c.val=1 ∧ e.val=1 ∧
  row7 a b=[10,6,8,17] ∧ row8 a b c=[1,13,17,15] ∧
  row9 a b c d=[5,12,14] ∧ row10 a b c d e=[11,5,10] ∧
  row11 a b c d e f=[1,7,6]
instance (a b c d e f : Fin 2) : Decidable (SixProfile a b c d e f) := by
  unfold SixProfile
  infer_instance

def NineTailResult (a b c d e f g : Fin 2) : Prop :=
  row11 a b c d e f=[1,7,(row11 a b c d e f).getD 2 0] ∧
  (((row11 a b c d e f).getD 2 0+g.val)/10=0 →
    6≤(row11 a b c d e f).getD 2 0 ∧ (row11 a b c d e f).getD 2 0≤9 ∧
    ((row11 a b c d e f).getD 2 0=6 → SixProfile a b c d e f))
instance (a b c d e f g : Fin 2) : Decidable (NineTailResult a b c d e f g) := by
  unfold NineTailResult
  infer_instance

theorem nine_tail_certificate : ∀ a b c d e f g : Fin 2,
    a.val=1 → NineTailResult a b c d e f g := by decide

#print axioms nine_tail_certificate
end W20ScalarT240.Terminal5ThreeNineTail

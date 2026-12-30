import P196.W20ScalarT240.Terminal0FiveTailAlgebra
import P196.W20ScalarT240.Terminal5ThreeNineSixthAlgebra

namespace W20ScalarT240.Terminal0FiveSeventh
open ExceptionalPrefix Terminal76Boundary Terminal0FiveTail Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row1 (y z : Fin 19) (a : Fin 2) : List Nat :=
  (step 0 [17,3,6,10,5,y.val,z.val] a.val).take 6
def row2 (y z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 1 (row1 y z a) b.val).take 6
def row3 (y z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 2 (row2 y z a b) c.val).take 6
def row4 (y z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 3 (row3 y z a b c) d.val).take 6
def row5 (y z : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 4 (row4 y z a b c d) e.val).take 5

def SeventhResult (y z : Nat) : Prop :=
  (y=9 → z=5 ∨ z=6) ∧
  (y=16 → z=0 ∨ z=1 ∨ z=2 ∨ z=9 ∨ z=10 ∨ z=11) ∧
  (y=18 → z=5 ∨ z=6 ∨ z=14 ∨ z=15)

def SeventhGate (y z : Fin 19) (a b c d e : Fin 2) : Prop :=
  FiveTailCuts y.val ((z.val+a.val)/10)
    (((row1 y z a).getD 5 0+b.val)/10)
    (((row2 y z a b).getD 5 0+c.val)/10)
    (((row3 y z a b c).getD 5 0+d.val)/10)
    (((row4 y z a b c d).getD 5 0+e.val)/10) →
  (row5 y z a b c d e).take 4=[7,10,3,9] →
  AllowedFifth ((row5 y z a b c d e).getD 4 0) → SeventhResult y.val z.val
noncomputable instance (y z : Fin 19) (a b c d e : Fin 2) :
    Decidable (SeventhGate y z a b c d e) := by
  letI (n A B C D E : Nat) : Decidable (FiveTailCuts n A B C D E) := by
    unfold FiveTailCuts
    infer_instance
  letI (n : Nat) : Decidable (AllowedFifth n) := by
    unfold AllowedFifth
    infer_instance
  letI (n m : Nat) : Decidable (SeventhResult n m) := by
    unfold SeventhResult
    infer_instance
  unfold SeventhGate
  infer_instance

theorem seventh_at_9 : ∀ z : Fin 19, ∀ a b c d e : Fin 2,
    SeventhGate (9 : Fin 19) z a b c d e := by decide
theorem seventh_at_16 : ∀ z : Fin 19, ∀ a b c d e : Fin 2,
    SeventhGate (16 : Fin 19) z a b c d e := by decide
theorem seventh_at_18 : ∀ z : Fin 19, ∀ a b c d e : Fin 2,
    SeventhGate (18 : Fin 19) z a b c d e := by decide

theorem seventh_certificate (y z : Fin 19) (a b c d e : Fin 2)
    (hy : y.val=9 ∨ y.val=16 ∨ y.val=18) : SeventhGate y z a b c d e := by
  rcases hy with h | h | h
  · have eq : y=(9 : Fin 19) := Fin.ext h
    subst y
    exact seventh_at_9 z a b c d e
  · have eq : y=(16 : Fin 19) := Fin.ext h
    subst y
    exact seventh_at_16 z a b c d e
  · have eq : y=(18 : Fin 19) := Fin.ext h
    subst y
    exact seventh_at_18 z a b c d e

#print axioms seventh_at_9
#print axioms seventh_at_16
#print axioms seventh_at_18
#print axioms seventh_certificate
end W20ScalarT240.Terminal0FiveSeventh

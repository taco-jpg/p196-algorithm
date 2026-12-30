import P196.W20ScalarT240.Terminal0FiveSeventhAlgebra
import P196.W20ScalarT240.Terminal5ThreeNineClosedProfile

namespace W20ScalarT240.Terminal0FiveEighth
open ExceptionalPrefix Terminal76Boundary Terminal0FiveTail Terminal0FiveSeventh Terminal5ThreeNineClosedProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def eighthChoices (y z : Nat) : List Nat :=
  match y,z with
  | 9,5 => [1,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18]
  | 9,6 => [0,1,3,10,12]
  | 16,0 => [1,5,6,9,10,14,15,18]
  | 16,1 => [0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17]
  | 16,2 => []
  | 16,9 => [10,14,15,18]
  | 16,10 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
  | 16,11 => []
  | 18,5 => [1,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18]
  | 18,6 => [0,1,3,10,12]
  | 18,14 => [1,3,4,5,6,7,8,10,12,13,14,15,16,17,18]
  | 18,15 => [0,1,3,9,10,12]
  | _,_ => []

def row0 (y z w : Fin 19) : List Nat := [17,3,6,10,5,y.val,z.val,w.val]
def row1 (y z w : Fin 19) (a : Fin 2) : List Nat :=
  (step 0 (row0 y z w) a.val).take 7
def row2 (y z w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 1 (row1 y z w a) b.val).take 7
def row3 (y z w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 2 (row2 y z w a b) c.val).take 7
def row4 (y z w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 3 (row3 y z w a b c) d.val).take 7
def row5 (y z w : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 4 (row4 y z w a b c d) e.val).take 6

def EighthGate (y z w : Fin 19) (a b c d e : Fin 2) : Prop :=
  FiveTailCuts y.val (Terminal9FourNineSmall.highTwo (row0 y z w) 6 a.val)
    (Terminal9FourNineSmall.highTwo (row1 y z w a) 5 b.val)
    (Terminal9FourNineSmall.highTwo (row2 y z w a b) 5 c.val)
    (Terminal9FourNineSmall.highTwo (row3 y z w a b c) 5 d.val)
    (Terminal9FourNineSmall.highTwo (row4 y z w a b c d) 5 e.val) →
  (row5 y z w a b c d e).take 4=[7,10,3,9] →
  ClosedSixthProfile ((row5 y z w a b c d e).getD 4 0)
    ((row5 y z w a b c d e).getD 5 0) → w.val ∈ eighthChoices y.val z.val

noncomputable instance (y z w : Fin 19) (a b c d e : Fin 2) :
    Decidable (EighthGate y z w a b c d e) := by
  letI (n A B C D E : Nat) : Decidable (FiveTailCuts n A B C D E) := by
    unfold FiveTailCuts
    infer_instance
  letI (n m : Nat) : Decidable (ClosedSixthProfile n m) := by
    unfold ClosedSixthProfile
    infer_instance
  unfold EighthGate
  infer_instance

#print axioms eighthChoices
#print axioms EighthGate
end W20ScalarT240.Terminal0FiveEighth

import P196.W20ScalarT240.Terminal69OneFourthAlgebra

namespace W20ScalarT240.Terminal69OneTwoTwo
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row70 (a : Fin 2) : List Nat :=
  (step 69 [12,10,1,2,2] a.val).take 5
def row71 (a b : Fin 2) : List Nat :=
  (step 70 (row70 a) b.val).take 5
def row72 (a b c : Fin 2) : List Nat :=
  (step 71 (row71 a b) c.val).take 5
def row73 (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 a b c) d.val).take 4

def Result (a b c d : Fin 2) : Prop :=
  a.val+c.val≤1 ∧
  row70 a=[5,1,3,4,4+a.val] ∧
  row71 a b=[13,6,4,7,8+a.val] ∧
  row72 a b c=[7,13,8,14,16+2*a.val+c.val] ∧
  row73 a b c d=[11,12,13,12+2*a.val+c.val]

theorem certificate : ∀ a b c d : Fin 2,
    (row73 a b c d).getD 2 0≠14 → Result a b c d := by
  unfold Result
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal69OneTwoTwo

import P196.W20ScalarT240.Terminal69OneFourthAlgebra

namespace W20ScalarT240.Terminal65ThirteenEightFourteenSixEightClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row66 (a : Fin 2) : List Nat :=
  (step 65 [5,13,8,14,16,8] a.val).take 6
def row67 (a b : Fin 2) : List Nat :=
  (step 66 (row66 a) b.val).take 6
def row68 (a b c : Fin 2) : List Nat :=
  (step 67 (row67 a b) c.val).take 6
def row69 (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 a b c) d.val).take 5

theorem early_profile (a b c d : Fin 2) :
    row69 a b c d=[12,10,1,1,5+2*a.val+c.val] ∧
    5+2*a.val+c.val≤8 := by
  have checked : ∀ a b c d : Fin 2,
      row69 a b c d=[12,10,1,1,5+2*a.val+c.val] ∧
      5+2*a.val+c.val≤8 := by
    decide +kernel
  exact checked a b c d

theorem one_fourth_zero (b c d : Fin 2) :
    (Terminal69OneFourth.row73 1 0 b c d).getD 2 0≤10 := by
  have checked : ∀ b c d : Fin 2,
      (Terminal69OneFourth.row73 1 0 b c d).getD 2 0≤10 := by
    decide +kernel
  exact checked b c d

#print axioms early_profile
#print axioms one_fourth_zero
end W20ScalarT240.Terminal65ThirteenEightFourteenSixEightClosed

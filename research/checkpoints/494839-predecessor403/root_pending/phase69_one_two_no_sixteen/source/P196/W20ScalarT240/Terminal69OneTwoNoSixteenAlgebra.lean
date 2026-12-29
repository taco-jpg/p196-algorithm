import P196.W20ScalarT240.Terminal69OneFourthAlgebra

namespace W20ScalarT240.Terminal69OneTwoNoSixteen
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem two_prefix : ∀ a b c d : Fin 2,
    (Terminal69OneFourth.row73 2 a b c d).getD 2 0=16 →
    Terminal69OneFourth.row72 2 a b c=[7,13,8,17] := by
  decide +kernel

theorem coordinate_fourth (r d : Nat) :
    (step 72 [7,13,8,17,r] d).getD 3 0=
      (r+1)%10+(17+(r+d)/10)%10 := by
  rfl

theorem fourth_bound (r d : Nat) (hr : r≤18) (hd : d≤1) :
    (step 72 [7,13,8,17,r] d).getD 3 0≤17 := by
  rw [coordinate_fourth]
  have quotient : (r+d)/10≤1 := by omega
  have high : (17+(r+d)/10)%10≤8 := by omega
  have low := Nat.mod_lt (r+1) (by decide : 0<10)
  omega

#print axioms two_prefix
#print axioms coordinate_fourth
#print axioms fourth_bound
end W20ScalarT240.Terminal69OneTwoNoSixteen

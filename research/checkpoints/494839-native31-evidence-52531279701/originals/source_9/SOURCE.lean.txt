import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSeventeenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem coordinate62_lower (y : Fin 19) (a : Fin 2) :
    3≤((step 62 [15,12,17,13,5,13,y.val] a.val).take 7).getD 6 0 := by
  change 3≤(y.val+1)%10+(13+(y.val+a.val)/10)%10
  have hy := y.isLt
  have ha := a.isLt
  have hq : (y.val+a.val)/10≤1 := by omega
  have quotientCases : (y.val+a.val)/10=0 ∨ (y.val+a.val)/10=1 := by omega
  rcases quotientCases with zero | one
  · rw [zero]
    change 3≤(y.val+1)%10+3
    omega
  · rw [one]
    change 3≤(y.val+1)%10+4
    omega

theorem coordinate63 (z c : Nat) :
    ((step 63 [7,9,11,12,9,9,z] c).take 7).getD 6 0=
      (z+1)%10+(z+c)%10 := by
  rfl

theorem coordinate64 (v d : Nat) (hd : (v+d)/10=0) :
    ((step 64 [15,9,3,5,9,9,v] d).take 6).getD 5 0=v+9 := by
  change v%10+(9+(v+d)/10)%10=v+9
  rw [hd]
  omega

theorem seventh_lower (z v c : Nat) (hz : 3≤z) (hc : c≤1)
    (gate : (z+c)/10=0) (image : v=(z+1)%10+(z+c)%10) :
    7≤v := by
  omega

#print axioms seventh_lower
end W20ScalarT240.Terminal56SixSixteenSeventeenClosed

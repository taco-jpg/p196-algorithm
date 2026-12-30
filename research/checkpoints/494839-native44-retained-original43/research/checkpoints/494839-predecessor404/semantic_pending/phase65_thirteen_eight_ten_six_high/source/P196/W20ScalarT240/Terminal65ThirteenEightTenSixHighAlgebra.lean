import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65ThirteenEightTenSixHigh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem fifth69_image (z d : Nat) :
    ((step 68 [3,18,10,9,9,z] d).take 5).getD 4 0=
      (z+1)%10+(9+(z+d)/10)%10 := by
  rfl

theorem fifth69_upper (z d : Nat) (gate : (z+d)/10=1) :
    ((step 68 [3,18,10,9,9,z] d).take 5).getD 4 0≤9 := by
  rw [fifth69_image,gate]
  change (z+1)%10+0≤9
  have bound := Nat.mod_lt (z+1) (by decide : 0<10)
  omega

#print axioms fifth69_image
#print axioms fifth69_upper
end W20ScalarT240.Terminal65ThirteenEightTenSixHigh

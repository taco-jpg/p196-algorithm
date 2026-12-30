import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65ThirteenEightTenEightSmallClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem sixth66_image (z a : Nat) :
    ((step 65 [5,13,8,10,8,z] a).take 6).getD 5 0=
      z%10+(z+a)%10 := by rfl

theorem sixth67_image (u b : Nat) :
    ((step 66 [11,6,18,0,18,u] b).take 6).getD 5 0=
      (u+1)%10+(18+(u+b)/10)%10 := by rfl

/-- The old fifth-column carry gates constrain the new sixth coefficient. -/
theorem sixth_small_values (z a u b v c : Nat)
    (hz : z≤13) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (first : (z+a)/10=1)
    (image66 : u=z%10+(z+a)%10)
    (image67 : v=(u+1)%10+(18+(u+b)/10)%10)
    (third : (v+c)/10=0) : z=9 ∨ z=10 := by
  have lower : 9≤z := by omega
  by_cases upper : z≤10
  · omega
  · have eleven : 11≤z := by omega
    have modZ : z%10=z-10 := by omega
    have modZA : (z+a)%10=z+a-10 := by omega
    rw [modZ,modZA] at image66
    have boundsU : 2≤u ∧ u≤7 := by omega
    have modU : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    have divU : (u+b)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [modU,divU] at image67
    omega

#print axioms sixth66_image
#print axioms sixth67_image
#print axioms sixth_small_values
end W20ScalarT240.Terminal65ThirteenEightTenEightSmallClosed

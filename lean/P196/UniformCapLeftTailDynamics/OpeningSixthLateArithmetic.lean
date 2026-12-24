import Init

/-! Arithmetic of the phase4 suffix[18,9,9,5] obstruction.
The physical adapter supplies every equation from shared actual rows. -/
namespace UniformCapLeftTailDynamics.OpeningSixthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem eighteen_nine_late_obstruction
    (k5 a7 k8 a9 w8 z8 z9 x9 x10 : Nat)
    (hk5 : k5≤1) (ha7 : a7≤1) (hk8 : k8≤1) (ha9 : a9≤1)
    (hw8 : w8≤18) (hz9 : z9≤18)
    (hw8eq : w8=(8+k5+a7)%10+(8+k5)%10)
    (hz8eq : z8=4+(8+k5+a7)/10)
    (hx9eq : x9=(8+(z8+(w8+k8)/10)/10)%10+z8%10)
    (hz9eq : z9=(z8+(w8+k8)/10)%10+w8%10)
    (hx10eq : x10=(x9+(z9+a9)/10)%10+(x9+1)%10)
    (hd9 : x9=12 ∨ x9=16) (hd10 : x10=5 ∨ x10=14) : False := by
  have hb7 : (8+k5+a7)/10≤1 := by omega
  have hz8lo : 4≤z8 := by omega
  have hz8hi : z8≤5 := by omega
  have ha8 : (w8+k8)/10≤1 := by omega
  have hb8 : (z8+(w8+k8)/10)/10=0 := by omega
  have hx9simple : x9=8+z8 := by omega
  have hz8four : z8=4 := by omega
  have hx9twelve : x9=12 := by omega
  have hb7zero : (8+k5+a7)/10=0 := by omega
  have hw8sum : w8=16+2*k5+a7 := by omega
  have hw8lo : 16≤w8 := by omega
  have ha8one : (w8+k8)/10=1 := by omega
  have hz9lo : 11≤z9 := by omega
  have hb9 : (z9+a9)/10=1 := by omega
  have hx10six : x10=6 := by omega
  omega

#print axioms eighteen_nine_late_obstruction
end UniformCapLeftTailDynamics.OpeningSixthArithmetic

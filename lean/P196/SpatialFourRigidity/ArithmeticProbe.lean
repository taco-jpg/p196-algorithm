prelude
import Init.Omega
import Init.RCases

namespace SpatialFourRigidityProbe

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The exact abstract arithmetic helper from the frozen phase4 candidate. -/
theorem valid_phase4_x_arithmetic (x k : Nat)
    (hx : x≤18) (hk : k≤1)
    (he : (11+(x+k)/10)%10+(x+1)%10=10) :
    x=8 ∨ x=17 := by
  have hq : (x+k)/10≤1 := by
    clear he
    omega
  have hcases : (x+k)/10=0 ∨ (x+k)/10=1 := by
    clear he
    omega
  rcases hcases with hq0 | hq1
  · rw [hq0] at he
    change 1+(x+1)%10=10 at he
    left
    omega
  · rw [hq1] at he
    change 2+(x+1)%10=10 at he
    right
    omega

/-- Original numeric validity equation, without Defs or the label table. -/
theorem phase4_classification (z x a : Nat)
    (hz : z≤18) (hx : x≤18) (ha : a≤1)
    (he : (11+(x+(z+a)/10)/10)%10+(x+1)%10=10) :
    x=8 ∨ x=17 := by
  have hk : (z+a)/10≤1 := by
    clear hx he
    omega
  exact valid_phase4_x_arithmetic x ((z+a)/10) hx hk he

#print axioms valid_phase4_x_arithmetic
#print axioms phase4_classification

end SpatialFourRigidityProbe

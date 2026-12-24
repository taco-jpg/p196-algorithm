prelude
import Init.Omega

/-! A scalar obstruction to a shared-third-column lift of the displayed
uniform-six two-column cycle. The source rows (z,x,a) at times1,2,3 are
(12,8,0), (4,17,0), (4,12,0), with known right values4 and8 at times1 and2.
The same w2 occurs in both the odd update and the following low inlet.
No Cycle theorem, physical cap, or ordinary decimal orbit is assumed.

These are scalar normalization implications. A physical application must
derive these equations at the same absolute columns, retaining the actual
prefix carries and the required source/target coordinate margins. -/
namespace UniformSixRelaxationProbe.SharedThird

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Zero low carry and high inlet1 force a positive next coefficient.
No binary-carry assumption is needed for this scalar implication. -/
theorem odd_low_zero_next_positive (w k w' : Nat)
    (hzero : (w+k)/10=0)
    (hstep : w'=(w+k)%10+(w+1)%10) : 0<w' := by
  omega

/-- The same next coefficient cannot have both zero low carry and zero
residue in the following source row. -/
theorem shared_third_normalization_impossible (w k w' k' : Nat)
    (hzero : (w+k)/10=0)
    (hstep : w'=(w+k)%10+(w+1)%10)
    (hzero' : (w'+k')/10=0)
    (hresidue : w'%10=0) : False := by
  have hp := odd_low_zero_next_positive w k w' hzero hstep
  omega

/-- Exact displayed-row equations. The odd step1->2 has high inlet1
from z1=12,x1=8,u1=4. The even step2->3 has high inlet0
from z2=4,x2=17,u2=8 and retains z3=4. -/
theorem trace_123_shared_third_impossible (w1 k1 w2 k2 : Nat)
    (ha1 : (w1+k1)/10=0)
    (hodd : w2=(w1+k1)%10+
      (w1+(12+(8+4/10)/10)/10)%10)
    (ha2 : (w2+k2)/10=0)
    (heven : 4=(4+0)%10+
      (w2+(4+(17+8/10)/10)/10)%10) : False := by
  change w2=(w1+k1)%10+(w1+1)%10 at hodd
  change 4=4+w2%10 at heven
  have hz : w2%10=0 := by omega
  exact shared_third_normalization_impossible w1 k1 w2 k2 ha1 hodd ha2 hz

#print axioms odd_low_zero_next_positive
#print axioms shared_third_normalization_impossible
#print axioms trace_123_shared_third_impossible
end UniformSixRelaxationProbe.SharedThird

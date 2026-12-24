import Init

/-! Scalar consequence of the actual phase1-to4 tail equations.
The physical adapter supplies these equations with its genuine carries. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem opening_third_residue_forces_six
    (q k1 k2 a3 a w2 z3 b3 x4 : Nat)
    (hq6 : 6≤q) (hq16 : q≤16)
    (hk1 : k1≤1) (hk2 : k2≤1) (ha3 : a3≤1)
    (ha : a=(q+k1)/10)
    (hw : w2=(q+k1)%10+(q+1)%10)
    (hz : z3=4+a+(w2+k2)/10+w2%10)
    (hb : b3=(z3+a3)/10)
    (hx : x4=5+2*a+b3) (hres : x4%9=5) : q=6 := by
  have haB : a≤1 := by omega
  have hwB : w2≤18 := by omega
  have hkB : (w2+k2)/10≤1 := by omega
  have hzB : z3≤15 := by omega
  have hbB : b3≤1 := by omega
  have hxB : x4≤8 := by omega
  have hx5 : x4=5 := by omega
  have ha0 : a=0 := by omega
  have hb0 : b3=0 := by omega
  have hq9 : q≤9 := by omega
  by_cases hq : q=9
  · have hk0 : k1=0 := by omega
    have hw9 : w2=9 := by omega
    have hz13 : 13≤z3 := by omega
    omega
  · have hq8 : q≤8 := by omega
    have hwe : w2=2*q+k1+1 := by omega
    have hw13 : 13≤w2 := by omega
    have hq2 : (w2+k2)/10=1 := by omega
    have hzm : z3+4=2*q+k1 := by omega
    omega

#print axioms opening_third_residue_forces_six
end UniformCapLeftTailDynamics

import Init

/-! Small arithmetic consequences for the actual root-third-eight branch.
The physical adapter must supply all variables from the same actual rows.
These implications assert no existence or global cap exclusion. -/
namespace UniformCapLeftTailDynamics.RootEightArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- The verified phase-three last domain forces the actual phase-one
third-cell outlet to zero in the root-third-eight branch. -/
theorem next_inlet_zero (q k w c x : Nat)
    (hq : q≤18) (hk : k≤1) (hw : w≤18) (hc : c≤1)
    (hx : x=7+(8+(q+k)/10+(w+c)/10)/10+(9+(q+k)/10)%10)
    (hd : x=12 ∨ x=16) : (q+k)/10=0 := by
  have ha : (q+k)/10≤1 := by omega
  have hb : (w+c)/10≤1 := by omega
  by_cases hz : (q+k)/10=0
  · exact hz
  · have ho : (q+k)/10=1 := by omega
    rw [ho] at hx
    have hb' : (9+(w+c)/10)/10≤1 := by omega
    change x=7+(9+(w+c)/10)/10 at hx
    omega

/-- If the phase-two third coefficient is nine, the same actual next
pairs force a phase-five last value between eleven and fourteen. -/
theorem phase2_nine_obstruction (k2 a3 a4 z3 z4 x4 x5 : Nat)
    (hk2 : k2≤1) (ha3 : a3≤1) (ha4 : a4≤1)
    (hz3 : z3=8+(9+k2)/10+9)
    (hz4 : z4=(z3+a3)%10+(z3+1)%10)
    (hx4 : x4=(16+(z3+a3)/10)%10+7)
    (hx5 : x5=(x4+(z4+a4)/10)%10+(z4+1)%10)
    (hd : x5=10 ∨ x5=15) : False := by
  have ha2 : (9+k2)/10≤1 := by omega
  have hz3lo : 17≤z3 := by omega
  have hz3hi : z3≤18 := by omega
  have hb3 : (z3+a3)/10=1 := by omega
  have hm3 : (z3+a3)%10=z3+a3-10 := by omega
  have hm31 : (z3+1)%10=z3-9 := by omega
  rw [hm3,hm31] at hz4
  have hz4lo : 15≤z4 := by omega
  have hz4hi : z4≤18 := by omega
  have hb4 : (z4+a4)/10=1 := by omega
  have hm41 : (z4+1)%10=z4-9 := by omega
  rw [hb3] at hx4
  have hx4v : x4=14 := by omega
  rw [hx4v,hb4,hm41] at hx5
  omega

/-- The opening third value eight fixes the same physical fourth cell. -/
theorem fourth_zero (v k : Nat) (hv : v≤18) (hk : k≤1)
    (h : 8+(v+k)/10+v%10=8) : v=0 := by
  by_cases hsmall : v<10
  · have hm : v%10=v := Nat.mod_eq_of_lt hsmall
    rw [hm] at h
    omega
  · have hq : (v+k)/10=1 := by omega
    rw [hq] at h
    omega

#print axioms next_inlet_zero
#print axioms phase2_nine_obstruction
#print axioms fourth_zero
end UniformCapLeftTailDynamics.RootEightArithmetic

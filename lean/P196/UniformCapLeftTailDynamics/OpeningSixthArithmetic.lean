import Init

/-! Numeric implications used by the sixth-root physical continuation.
Every displayed equation must be supplied from the same actual rows by
the physical adapter. This file asserts no cap existence or exclusion. -/
namespace UniformCapLeftTailDynamics.OpeningSixthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The phase-four third-ten branch forces its fourth coefficient18. -/
theorem phase4_ten_fourth_eighteen
    (v d w5 k5 w6 k6 z7 a7 z8 a8 x9 : Nat)
    (hv : v≤18) (hd : d≤1) (hk5 : k5≤1) (hk6 : k6≤1)
    (ha7 : a7≤1) (ha8 : a8≤1)
    (hw5 : w5=(v+d)/10+(v+1)%10)
    (hw6 : w6=(w5+k5)%10+w5%10)
    (hz7 : z7=1+(w5+k5)/10+(w6+k6)/10+w6%10)
    (hz8 : z8=6+2*((w5+k5)/10)+(z7+a7)/10)
    (hx9 : x9=8+(z8+a8)/10+z8%10)
    (hdom : x9=12 ∨ x9=16) : v=18 := by
  have hk4 : (v+d)/10≤1 := by omega
  have hw5B : w5≤10 := by omega
  have hw6B : w6≤18 := by omega
  have ha5 : (w5+k5)/10≤1 := by omega
  have ha6 : (w6+k6)/10≤1 := by omega
  have hz7B : z7≤12 := by omega
  have hb7 : (z7+a7)/10≤1 := by omega
  have hz8B : z8≤9 := by omega
  have hb8 : (z8+a8)/10≤1 := by omega
  have hm8 : z8%10=z8 := Nat.mod_eq_of_lt (by omega)
  rw [hm8] at hx9
  have ha51 : (w5+k5)/10=1 := by omega
  have hb70 : (z7+a7)/10=0 := by omega
  have hw510 : w5=10 := by
    by_cases hnine : w5=9
    · have hk51 : k5=1 := by omega
      have hw69 : w6=9 := by omega
      have hz7lo : 11≤z7 := by omega
      omega
    · omega
  omega

/-- The phase-four third-eleven branch forces its fourth coefficient7 or16. -/
theorem phase4_eleven_fourth_domain
    (v d w5 k5 w6 k6 z7 a7 z8 a8 x9 : Nat)
    (hv : v≤18) (hd : d≤1) (hk5 : k5≤1) (hk6 : k6≤1)
    (ha7 : a7≤1) (ha8 : a8≤1)
    (hw5 : w5=1+(v+d)/10+(v+1)%10)
    (hw6 : w6=(w5+k5)%10+w5%10)
    (hz7 : z7=3+(w5+k5)/10+(w6+k6)/10+w6%10)
    (hz8 : z8=10+2*((w5+k5)/10)+(z7+a7)/10)
    (hx9 : x9=8+(z8+a8)/10+z8%10)
    (hdom : x9=12 ∨ x9=16) : v=7 ∨ v=16 := by
  have hk4 : (v+d)/10≤1 := by omega
  have hw5B : w5≤11 := by omega
  have hw6B : w6≤18 := by omega
  have ha5 : (w5+k5)/10≤1 := by omega
  have ha6 : (w6+k6)/10≤1 := by omega
  have hz7B : z7≤14 := by omega
  have hb7 : (z7+a7)/10≤1 := by omega
  have hz8lo : 10≤z8 := by omega
  have hz8hi : z8≤13 := by omega
  have hb8 : (z8+a8)/10=1 := by omega
  have hm8 : z8%10=z8-10 := by omega
  rw [hb8,hm8] at hx9
  have ha51 : (w5+k5)/10=1 := by omega
  have hb71 : (z7+a7)/10=1 := by omega
  have hw59 : w5=9 := by
    by_cases hnine : w5=9
    · exact hnine
    · have hw5lo : 10≤w5 := by omega
      have hw6small : w6≤3 := by omega
      have ha60 : (w6+k6)/10=0 := by omega
      have hz7small : z7≤7 := by omega
      omega
  omega

/-- The phase-four third-twelve branch cannot have fourth0,1,or9. -/
theorem phase4_twelve_small_fourth_rejected
    (v d w5 k5 b7 z8 a8 x9 : Nat)
    (hv : v=0 ∨ v=1 ∨ v=9) (hd : d≤1) (hk5 : k5≤1)
    (hb7 : b7≤1) (ha8 : a8≤1)
    (hw5 : w5=2+(v+d)/10+(v+1)%10)
    (hz8 : z8=14+2*((w5+k5)/10)+b7)
    (hx9 : x9=8+(z8+a8)/10+z8%10)
    (hdom : x9=12 ∨ x9=16) : False := by
  have hw5B : w5≤4 := by rcases hv with rfl|rfl|rfl <;> omega
  have ha50 : (w5+k5)/10=0 := by omega
  have hz8lo : 14≤z8 := by omega
  have hz8hi : z8≤15 := by omega
  have hb8 : (z8+a8)/10=1 := by omega
  have hm8 : z8%10=z8-10 := by omega
  rw [hb8,hm8] at hx9
  omega

#print axioms phase4_ten_fourth_eighteen
#print axioms phase4_eleven_fourth_domain
#print axioms phase4_twelve_small_fourth_rejected
end UniformCapLeftTailDynamics.OpeningSixthArithmetic

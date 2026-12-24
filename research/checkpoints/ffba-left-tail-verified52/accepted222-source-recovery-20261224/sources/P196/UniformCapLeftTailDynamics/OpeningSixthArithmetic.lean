import Init

/-! Numeric implications used by the sixth-root physical continuation.
Every displayed equation must be supplied from the same actual rows by
the physical adapter. This file asserts no cap existence or exclusion. -/
namespace UniformCapLeftTailDynamics.OpeningSixthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A closed 19*2^5 scalar certificate; it enumerates no cap words. -/
private theorem ten_finite :
    ∀ (v : Fin 19) (d k5 k6 a7 a8 : Fin 2),
      let w5 := (v.val+d.val)/10+(v.val+1)%10
      let w6 := (w5+k5.val)%10+w5%10
      let z7 := 1+(w5+k5.val)/10+(w6+k6.val)/10+w6%10
      let z8 := 6+2*((w5+k5.val)/10)+(z7+a7.val)/10
      let x9 := 8+(z8+a8.val)/10+z8%10
      (x9=12 ∨ x9=16) → v.val=18 := by
  decide

/-- A separate closed 19*2^5 scalar certificate. -/
private theorem eleven_finite :
    ∀ (v : Fin 19) (d k5 k6 a7 a8 : Fin 2),
      let w5 := 1+(v.val+d.val)/10+(v.val+1)%10
      let w6 := (w5+k5.val)%10+w5%10
      let z7 := 3+(w5+k5.val)/10+(w6+k6.val)/10+w6%10
      let z8 := 10+2*((w5+k5.val)/10)+(z7+a7.val)/10
      let x9 := 8+(z8+a8.val)/10+z8%10
      (x9=12 ∨ x9=16) → v.val=7 ∨ v.val=16 := by
  decide

/-- The three displayed small coefficients and four bits give 48 cases. -/
private theorem twelve_small_finite :
    ∀ (i : Fin 3) (d k5 b7 a8 : Fin 2),
      let v : Nat := if i.val=0 then 0 else if i.val=1 then 1 else 9
      let w5 := 2+(v+d.val)/10+(v+1)%10
      let z8 := 14+2*((w5+k5.val)/10)+b7.val
      let x9 := 8+(z8+a8.val)/10+z8%10
      (x9=12 ∨ x9=16) → False := by
  decide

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
  subst w5 w6 z7 z8 x9
  exact ten_finite ⟨v,Nat.lt_succ_of_le hv⟩
    ⟨d,Nat.lt_succ_of_le hd⟩ ⟨k5,Nat.lt_succ_of_le hk5⟩
    ⟨k6,Nat.lt_succ_of_le hk6⟩ ⟨a7,Nat.lt_succ_of_le ha7⟩
    ⟨a8,Nat.lt_succ_of_le ha8⟩ hdom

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
  subst w5 w6 z7 z8 x9
  exact eleven_finite ⟨v,Nat.lt_succ_of_le hv⟩
    ⟨d,Nat.lt_succ_of_le hd⟩ ⟨k5,Nat.lt_succ_of_le hk5⟩
    ⟨k6,Nat.lt_succ_of_le hk6⟩ ⟨a7,Nat.lt_succ_of_le ha7⟩
    ⟨a8,Nat.lt_succ_of_le ha8⟩ hdom

/-- The phase-four third-twelve branch cannot have fourth0,1,or9. -/
theorem phase4_twelve_small_fourth_rejected
    (v d w5 k5 b7 z8 a8 x9 : Nat)
    (hv : v=0 ∨ v=1 ∨ v=9) (hd : d≤1) (hk5 : k5≤1)
    (hb7 : b7≤1) (ha8 : a8≤1)
    (hw5 : w5=2+(v+d)/10+(v+1)%10)
    (hz8 : z8=14+2*((w5+k5)/10)+b7)
    (hx9 : x9=8+(z8+a8)/10+z8%10)
    (hdom : x9=12 ∨ x9=16) : False := by
  subst w5 z8 x9
  rcases hv with rfl | rfl | rfl
  · exact twelve_small_finite 0 ⟨d,Nat.lt_succ_of_le hd⟩
      ⟨k5,Nat.lt_succ_of_le hk5⟩ ⟨b7,Nat.lt_succ_of_le hb7⟩
      ⟨a8,Nat.lt_succ_of_le ha8⟩ hdom
  · exact twelve_small_finite 1 ⟨d,Nat.lt_succ_of_le hd⟩
      ⟨k5,Nat.lt_succ_of_le hk5⟩ ⟨b7,Nat.lt_succ_of_le hb7⟩
      ⟨a8,Nat.lt_succ_of_le ha8⟩ hdom
  · exact twelve_small_finite 2 ⟨d,Nat.lt_succ_of_le hd⟩
      ⟨k5,Nat.lt_succ_of_le hk5⟩ ⟨b7,Nat.lt_succ_of_le hb7⟩
      ⟨a8,Nat.lt_succ_of_le ha8⟩ hdom

#print axioms phase4_ten_fourth_eighteen
#print axioms phase4_eleven_fourth_domain
#print axioms phase4_twelve_small_fourth_rejected
end UniformCapLeftTailDynamics.OpeningSixthArithmetic

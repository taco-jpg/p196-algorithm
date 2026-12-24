import Init

/-! Arithmetic of the phase4 suffix[18,9,9,5] obstruction.
The physical adapter supplies every equation from shared actual rows. -/
namespace UniformCapLeftTailDynamics.OpeningSixthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Sixteen assignments of four bounded scalar inlets; no cap words. -/
private theorem late_finite :
    ∀ (k5 a7 k8 a9 : Fin 2),
      let w8 := (8+k5.val+a7.val)%10+(8+k5.val)%10
      let z8 := 4+(8+k5.val+a7.val)/10
      let x9 := (8+(z8+(w8+k8.val)/10)/10)%10+z8%10
      let z9 := (z8+(w8+k8.val)/10)%10+w8%10
      let x10 := (x9+(z9+a9.val)/10)%10+(x9+1)%10
      (x9=12 ∨ x9=16) → (x10=5 ∨ x10=14) → False := by
  decide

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
  subst w8 z8 z9 x9 x10
  exact late_finite ⟨k5,Nat.lt_succ_of_le hk5⟩
    ⟨a7,Nat.lt_succ_of_le ha7⟩ ⟨k8,Nat.lt_succ_of_le hk8⟩
    ⟨a9,Nat.lt_succ_of_le ha9⟩ hd9 hd10

#print axioms eighteen_nine_late_obstruction
end UniformCapLeftTailDynamics.OpeningSixthArithmetic

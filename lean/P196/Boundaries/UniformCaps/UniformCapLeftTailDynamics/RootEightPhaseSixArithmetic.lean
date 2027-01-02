import Init

/-! Scalar ports for the actual phase-six third-nine obstruction.
All quantities in a physical application come from the same retained rows.
This small finite implication does not enumerate caps or returning traces. -/
namespace UniformCapLeftTailDynamics.RootEightPhaseSixArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem ports_finite :
    ∀ z : Fin 9, ∀ k6 a7 k8 a9 a10 : Fin 2,
      let z7 := z.val+k6.val+9
      let x7 := z.val+2
      let b7 := (z7+a7.val)/10
      let w8 := (z7+a7.val)%10+z7%10
      let z8 := (x7+b7)%10+x7%10
      let a8 := (w8+k8.val)/10
      let x9 := (8+(z8+a8)/10)%10+z8%10
      let z9 := (z8+a8)%10+(w8+z8/10)%10
      let x10 := (x9+(z9+a9.val)/10)%10+(x9+1)%10
      let z10 := (z9+a9.val)%10+(z9+(x9+1)/10)%10
      let x11 := (x10+(z10+a10.val)/10)%10+
        (z10+(x10+1)/10)%10
      (x7+b7)/10=0 →
      (x9=12 ∨ x9=16) →
      (x10=5 ∨ x10=14) →
      (x11=10 ∨ x11=15) →
      k6.val=1 ∧ a7.val=1 := by
  decide +kernel

/-- The source prefix3 exit and the next actual third-cell outlet
are both forced to one. The phase-ten high carry retains its dependence
on the actual last coefficient, including the last-five branch. -/
theorem phase6_nine_ports
    (z k6 a7 k8 a9 a10 z7 x7 w8 z8 x9 z9 x10 z10 x11 : Nat)
    (hz : z≤8) (hk6 : k6≤1) (ha7 : a7≤1)
    (hk8 : k8≤1) (ha9 : a9≤1) (ha10 : a10≤1)
    (hz7 : z7=z+k6+9) (hx7 : x7=z+2)
    (hw8 : w8=(z7+a7)%10+z7%10)
    (h7out : (x7+(z7+a7)/10)/10=0)
    (hz8 : z8=(x7+(z7+a7)/10)%10+x7%10)
    (hx9 : x9=(8+(z8+(w8+k8)/10)/10)%10+z8%10)
    (hz9 : z9=(z8+(w8+k8)/10)%10+(w8+z8/10)%10)
    (hx10 : x10=(x9+(z9+a9)/10)%10+(x9+1)%10)
    (hz10 : z10=(z9+a9)%10+(z9+(x9+1)/10)%10)
    (hx11 : x11=(x10+(z10+a10)/10)%10+
      (z10+(x10+1)/10)%10)
    (hd9 : x9=12 ∨ x9=16) (hd10 : x10=5 ∨ x10=14)
    (hd11 : x11=10 ∨ x11=15) : k6=1 ∧ a7=1 := by
  subst z7
  subst x7
  subst w8
  subst z8
  subst x9
  subst z9
  subst x10
  subst z10
  subst x11
  exact ports_finite ⟨z,by omega⟩ ⟨k6,by omega⟩ ⟨a7,by omega⟩
    ⟨k8,by omega⟩ ⟨a9,by omega⟩ ⟨a10,by omega⟩ h7out hd9 hd10 hd11

#print axioms phase6_nine_ports
end UniformCapLeftTailDynamics.RootEightPhaseSixArithmetic

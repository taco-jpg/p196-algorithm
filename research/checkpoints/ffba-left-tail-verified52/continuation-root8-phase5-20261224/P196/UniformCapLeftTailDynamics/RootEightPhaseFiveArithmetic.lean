import Init

/-! A same-row phase-five outlet restriction.
The physical application supplies every carry and equation from the
original retained rows. This finite scalar check does not enumerate caps. -/
namespace UniformCapLeftTailDynamics.RootEightPhaseFiveArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev PhaseFiveTuple (z5 z6 x7 b7 : Nat) : Prop :=
  (z5,z6,x7,b7) ∈ ([(9,0,2,0),(10,2,4,0),(11,4,6,1),(12,6,8,1)] :
    List (Nat × Nat × Nat × Nat))

private theorem phase5_finite :
    ∀ z5 : Fin 15, ∀ a5 a6 b7 a8 : Fin 2,
      (z5.val+a5.val)/10=1 →
      let z6 := (z5.val+a5.val)%10+(z5.val+1)%10
      let x7 := (2+(z6+a6.val)/10)%10+z6%10
      (x7+b7.val)/10=0 →
      let z8 := (x7+b7.val)%10+x7%10
      let x9 := (8+(z8+a8.val)/10)%10+z8%10
      (x9=12 ∨ x9=16) →
      a5.val=1 ∧ PhaseFiveTuple z5.val z6 x7 b7.val := by
  decide +kernel

/-- The same phase-five outlet and phase-seven inward carry remain
paired with the actual adjacent-row coefficients. -/
theorem phase5_outlet_and_tuple
    (z5 a5 a6 b7 a8 z6 x7 z8 x9 : Nat)
    (hz5 : z5≤14) (ha5 : a5≤1) (ha6 : a6≤1)
    (hb7 : b7≤1) (ha8 : a8≤1)
    (h5out : (z5+a5)/10=1)
    (h6 : z6=(z5+a5)%10+(z5+1)%10)
    (h7 : x7=(2+(z6+a6)/10)%10+z6%10)
    (h7out : (x7+b7)/10=0)
    (h8 : z8=(x7+b7)%10+x7%10)
    (h9 : x9=(8+(z8+a8)/10)%10+z8%10)
    (hd9 : x9=12 ∨ x9=16) :
    a5=1 ∧ PhaseFiveTuple z5 z6 x7 b7 := by
  subst z6
  subst x7
  subst z8
  subst x9
  exact phase5_finite ⟨z5,by omega⟩ ⟨a5,by omega⟩ ⟨a6,by omega⟩
    ⟨b7,by omega⟩ ⟨a8,by omega⟩ h5out h7out hd9

#print axioms phase5_outlet_and_tuple
end UniformCapLeftTailDynamics.RootEightPhaseFiveArithmetic

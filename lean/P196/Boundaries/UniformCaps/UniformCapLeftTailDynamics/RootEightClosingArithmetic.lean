import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! Numeric inverse for the root-third-eight closing suffix.
The physical adapter must supply all three equations from the SAME
actual phase227 row. This source does not assert a returning cap. -/
namespace UniformCapLeftTailDynamics.RootEightClosing
open N152CarrySeparation.NeutralRunInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Target third8, target fourth0, and the actual outlet fixed by the
closing pair62 determine the source third9, second13, and true inlet1. -/
theorem closing_suffix_values (w z k : Nat)
    (hw : w≤18) (hz : z≤18) (hk : k≤1)
    (hout : (z+(w+k)/10)/10=1)
    (hthird : 8=(z+(w+k)/10)%10+(z+1)%10)
    (hfourth : 0=(w+k)%10+(w+(z+1)/10)%10) :
    w=9 ∧ z=13 ∧ k=1 := by
  have ha : (w+k)/10≤1 := by omega
  have hz13 : z=13 ∧ (w+k)/10=1 :=
    nonnine_cell_unique z 13 1 ((w+k)/10) 1
      hz (by decide) (by decide) ha (by decide)
      (by change (z+(w+k)/10)/10=1; exact hout)
      (by omega) (by omega)
  rw [hz13.1] at hfourth
  change 0=(w+k)%10+(w+1)%10 at hfourth
  have hw9 : w=9 := by omega
  have hk1 : k=1 := by omega
  exact ⟨hw9,hz13.1,hk1⟩

#print axioms closing_suffix_values
end UniformCapLeftTailDynamics.RootEightClosing

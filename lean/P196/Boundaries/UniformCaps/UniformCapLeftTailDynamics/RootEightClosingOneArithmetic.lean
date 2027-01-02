import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse
import Lean.PrivateName

/-! Scalar transports for the actual fifth-one closing branch.
Both coefficient inversions reuse existing checked inverse theorems. -/
namespace UniformCapLeftTailDynamics.RootEightClosingOneArithmetic
open N152CarrySeparation.NeutralRunInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

macro "existingRootEightClosingDigitPreimage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
    `UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair))

theorem one_preimage (m a : Nat) (hm : m≤18) (ha : a≤1)
    (hin : (m+a)/10=1)
    (hout : 1=(m+a)%10+(m+1)%10) : m=10 ∧ a=0 := by
  have hd : (m+1)%10+(m+a)%10=1 := by omega
  exact nonnine_cell_unique m 10 1 a 0 hm (by decide) (by decide) ha (by decide)
    (by simpa using hin) (by simpa using hd) (by rw [hd]; decide)

theorem ten_predecessor (v n a c : Nat)
    (hv : v=3 ∨ v=12) (hn : n≤18) (ha : a≤1) (hc : c≤1)
    (hout : 10=(v+(n+a)/10)%10+(n+(v+c)/10)%10) :
    n=7 ∨ n=16 := by
  have hb : (n+a)/10≤1 := by omega
  apply existingRootEightClosingDigitPreimage n a 7 hn ha (by decide)
  rcases hv with rfl|rfl
  · have hq : (3+c)/10=0 := by omega
    have hr : (3+(n+a)/10)%10=3+(n+a)/10 := by omega
    rw [hq,hr,Nat.add_zero] at hout
    left
    omega
  · have hq : (12+c)/10=1 := by omega
    have hr : (12+(n+a)/10)%10=2+(n+a)/10 := by omega
    rw [hq,hr] at hout
    right
    omega

theorem low_operand_ge_six (n a : Nat) (hn : n=7 ∨ n=16) (ha : a≤1) :
    6≤(n+a)%10 := by
  rcases hn with rfl|rfl <;> omega

theorem sixth_ge_nine (s a j : Nat) (hs : 6≤s) (ha : a≤1)
    (hin : (s+a)/10=0)
    (hout : j=(s+a)%10+(s+1)%10) : 9≤j := by
  have hs9 : s≤9 := by omega
  have hsum : s+a<10 := by omega
  have hm : (s+a)%10=s+a := Nat.mod_eq_of_lt hsum
  rw [hm] at hout
  by_cases he : s=9
  · subst s
    have ha0 : a=0 := by omega
    subst a
    change j=9 at hout
    omega
  · have hs8 : s≤8 := by omega
    have hr : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
    rw [hr] at hout
    omega

#print axioms one_preimage
#print axioms ten_predecessor
#print axioms low_operand_ge_six
#print axioms sixth_ge_nine
end UniformCapLeftTailDynamics.RootEightClosingOneArithmetic

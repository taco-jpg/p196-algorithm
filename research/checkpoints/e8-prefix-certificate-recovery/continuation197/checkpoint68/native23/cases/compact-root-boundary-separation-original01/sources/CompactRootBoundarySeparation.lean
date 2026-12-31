import CompactFreeOddRootBridge
import CompactVariableRoot
import CompactRootZeroLayer
import CompactRootTurnMerge
import CompactRootZeroFourthLayer
import Lean.PrivateName

/-! Separation from the original zero-cut donor.
The supplied families separate at time zero except highSecond, which may
match there and separates at time one. All word parameters are retained.
This does not establish predecessor closure or a width theorem. -/
namespace Rec0Rotation.CompactRootBoundarySeparation
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

macro "separationLowProfile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.lowProfile))

macro "separationLowSecond" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.lowSecond))

macro "separationHighProfile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.highProfile))

macro "separationHighSecond" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.highSecond))

macro "separationImpossibleProfile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.impossibleProfile))

private theorem lift_ne_donor (p : Time80 → Port)
    (hp : p 0 ≠ (⟨1,1,8⟩ : Port)) :
    liftEighty p ≠ zeroDonorProfile := by
  intro he
  apply hp
  have h0 := congrFun he (0 : Time)
  change p (0 : Time80) = donorPort 0 0 at h0
  rw [rootBridgeBoundaryPortZero] at h0
  exact h0

private theorem lift_ne_donor_one (p : Time80 → Port)
    (hp : p 1 ≠ (⟨1,1,0⟩ : Port)) :
    liftEighty p ≠ zeroDonorProfile := by
  intro he
  apply hp
  have h1 := congrFun he (1 : Time)
  change p (1 : Time80) = donorPort 0 1 at h1
  rw [rootBridgeBoundaryPortOne] at h1
  exact h1

theorem variable_root_ne_donor (f : Block → Bit) :
    liftEighty (CompactVariableRoot.rootFamily f) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hq := congrArg Port.hi he
  change (0 : Nat) = 1 at hq
  omega

theorem variable_outer_ne_donor (f a b e : Block → Bit) :
    liftEighty (CompactVariableRoot.outerProfile f a b e) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hlo := congrArg Port.lo he
  have hhi := congrArg Port.hi he
  have hd := congrArg Port.delay he
  change (e (0 : Block)).val = 1 at hlo
  change (f (0 : Block)).val = 1 at hhi
  change 4+5*(a (0 : Block)).val-(f (0 : Block)).val+(e (0 : Block)).val = 8 at hd
  have ha := (a (0 : Block)).isLt
  omega

theorem branch_one_ne_donor :
    liftEighty (CompactRootSecondLayer.branchOneInner) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hq := congrArg Port.lo he
  change (0 : Nat) = 1 at hq
  omega

theorem branch_zero_ne_donor :
    liftEighty (CompactRootZeroLayer.branchZeroInner) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hq := congrArg Port.delay he
  change (4 : Nat) = 8 at hq
  omega

theorem zero_outer_ne_donor (e : Block → Bit) :
    liftEighty (CompactRootZeroLayer.zeroOuterProfile e) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hq := congrArg Port.delay he
  change 3+(e (0 : Block)).val = 8 at hq
  have hb := (e (0 : Block)).isLt
  omega

theorem second_profile_ne_donor (c d : Block → Bit) :
    liftEighty (CompactRootSecondLayer.secondProfile c d) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hq := congrArg Port.lo he
  change (0 : Nat) = 1 at hq
  omega

theorem one_third_ne_donor (d e l : Block → Bit) :
    liftEighty (CompactRootOneThirdLayer.oneThirdProfile d e l) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hq := congrArg Port.hi he
  change (0 : Nat) = 1 at hq
  omega

theorem fourth_profile_ne_donor (v : Block → Bit) :
    liftEighty (CompactRootOneThirdLayer.fourthProfile v) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hq := congrArg Port.hi he
  change (0 : Nat) = 1 at hq
  omega

theorem zero_third_ne_donor (h v : Block → Bit) :
    liftEighty (CompactRootZeroThirdLayer.zeroThirdProfile h v) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hq := congrArg Port.hi he
  change (0 : Nat) = 1 at hq
  omega

theorem zero_fourth_ne_donor (v l a : Block → Bit) :
    liftEighty (CompactRootZeroFourthLayer.zeroFourthProfile v l a) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hd := congrArg Port.delay he
  change 1+5*(v (0 : Block)).val+(l (0 : Block)).val = 8 at hd
  have hv := (v (0 : Block)).isLt
  have hl := (l (0 : Block)).isLt
  omega

theorem turn_profile_ne_donor (f : Block → Bit) :
    liftEighty (CompactRootOneFourthLayer.turnProfile f) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hlo := congrArg Port.lo he
  have hd := congrArg Port.delay he
  change (f (0 : Block)).val = 1 at hlo
  change 8+(f (0 : Block)).val = 8 at hd
  omega

theorem low_profile_ne_donor :
    liftEighty (separationLowProfile) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hq := congrArg Port.lo he
  change (0 : Nat) = 1 at hq
  omega

theorem low_second_ne_donor (z : Block → Bit) :
    liftEighty (separationLowSecond z) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hq := congrArg Port.hi he
  change (0 : Nat) = 1 at hq
  omega

theorem high_profile_ne_donor :
    liftEighty (separationHighProfile) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hq := congrArg Port.delay he
  change (5 : Nat) = 8 at hq
  omega

theorem high_second_ne_donor (z v : Block → Bit) :
    liftEighty (separationHighSecond z v) ≠ zeroDonorProfile := by
  apply lift_ne_donor_one
  intro he
  have hq := congrArg Port.lo he
  change (0 : Nat) = 1 at hq
  omega

theorem impossible_profile_ne_donor :
    liftEighty (separationImpossibleProfile) ≠ zeroDonorProfile := by
  apply lift_ne_donor
  intro he
  have hq := congrArg Port.delay he
  change (0 : Nat) = 8 at hq
  omega

/-- The exact time-zero match does not identify the full profile. -/
theorem high_second_matches_donor_at_zero_iff (z v : Block → Bit) :
    (liftEighty (separationHighSecond z v)) (0 : Time) = zeroDonorProfile 0 ↔
      (z (0 : Block)).val = 1 := by
  change (⟨(z (0 : Block)).val,1,7+(z (0 : Block)).val⟩ : Port) =
    donorPort 0 0 ↔ (z (0 : Block)).val = 1
  rw [rootBridgeBoundaryPortZero]
  constructor
  · intro he
    exact congrArg Port.lo he
  · intro hz
    rw [hz]

#print axioms variable_root_ne_donor
#print axioms variable_outer_ne_donor
#print axioms branch_one_ne_donor
#print axioms branch_zero_ne_donor
#print axioms zero_outer_ne_donor
#print axioms second_profile_ne_donor
#print axioms one_third_ne_donor
#print axioms fourth_profile_ne_donor
#print axioms zero_third_ne_donor
#print axioms zero_fourth_ne_donor
#print axioms turn_profile_ne_donor
#print axioms low_profile_ne_donor
#print axioms low_second_ne_donor
#print axioms high_profile_ne_donor
#print axioms high_second_ne_donor
#print axioms impossible_profile_ne_donor
#print axioms high_second_matches_donor_at_zero_iff
end Rec0Rotation.CompactRootBoundarySeparation

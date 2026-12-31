import CompactRootBoundarySeparation
import CompactRootZeroSecondLayer
import CompactRootZeroOneObstruction
import CompactVariableRootExtraLink
import Lean.PrivateName

/-! Three remaining short-path boundaries.
The P000 statement consumes one actual incoming Link and the existing
block-start constraint; no scalar predecessor classification is repeated. -/
namespace Rec0Rotation.CompactRootShortBoundarySeparation
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

macro "shortBoundaryOriginalLiftNeDonor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootBoundarySeparation
    `Rec0Rotation.CompactRootBoundarySeparation.lift_ne_donor))
macro "shortBoundaryOriginalZeroConstraints" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactVariableRootExtraLink
    `Rec0Rotation.CompactVariableRootExtraLink.block_constraints))

theorem zero_second_profile_ne_donor (e a b : Block → Bit) :
    liftEighty (CompactRootZeroSecondLayer.zeroSecondProfile e a b) ≠
      zeroDonorProfile := by
  apply shortBoundaryOriginalLiftNeDonor
  intro he
  have hd := congrArg Port.delay he
  change (a (0 : Block)).val-(e (0 : Block)).val=8 at hd
  have ha := (a (0 : Block)).isLt
  omega

theorem zero_one_dead_profile_ne_donor :
    liftEighty CompactRootZeroOneObstruction.zeroOneDeadProfile ≠
      zeroDonorProfile := by
  apply shortBoundaryOriginalLiftNeDonor
  intro he
  have hlo := congrArg Port.lo he
  change (0 : Nat)=1 at hlo
  omega

/-- The actual incoming profile into P000 already has high carry zero at
time zero. No extra incoming Link or free boundary value is assumed. -/
theorem zero_predecessor_incoming_ne_donor
    (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x)
      (liftEighty (CompactVariableRoot.outerProfile
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)))) :
    liftEighty p ≠ zeroDonorProfile := by
  apply shortBoundaryOriginalLiftNeDonor
  intro he
  have hx := (shortBoundaryOriginalZeroConstraints
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    p x h (0 : Block)).2.1 rfl rfl
  change x (0 : Time80)=1 at hx
  have hs := h (0 : Time)
  change Step 0 (p 0) (x 0) (x 1) ⟨0,0,4⟩ at hs
  have hhigh := hs.2.2.2.2.1
  change (x (0 : Time80)+0)/10=(p 0).hi at hhigh
  rw [hx] at hhigh
  change (0 : Nat)=(p 0).hi at hhigh
  have hbad := congrArg Port.hi he
  change (p 0).hi=1 at hbad
  omega

#print axioms zero_second_profile_ne_donor
#print axioms zero_one_dead_profile_ne_donor
#print axioms zero_predecessor_incoming_ne_donor
end Rec0Rotation.CompactRootShortBoundarySeparation

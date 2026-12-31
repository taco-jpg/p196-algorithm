import CompactRootTurnMerge
import CompactFreeOddRootBridge
import Lean.PrivateName

/-! Short original incoming paths cannot start at the zero-cut donor.
Only existing start classifications and the original phase-zero Step
are used. No actual compact row or arbitrary-width cap is assumed. -/
namespace Rec0Rotation.CompactRootTurnIncomingBoundary
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootOneFourthLayer
open Rec0Rotation.CompactFreeOddRootBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

macro "turnBoundaryStart" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.turn_start))
macro "turnBoundaryLowStart" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.low_second_start))
macro "turnBoundaryLowSecond" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.lowSecond))

private theorem donor_zero_of_lift_eq (p : Time80 → Port)
    (he : liftEighty p=zeroDonorProfile) :
    p 0=(⟨1,1,8⟩ : Port) := by
  have h0 := congrFun he (0 : Time)
  change p (0 : Time80)=donorPort 0 0 at h0
  rw [rootBridgeBoundaryPortZero] at h0
  exact h0

/-- An actual incoming original Link into Turn has a source profile
different from the complete original donor, independently of its column. -/
theorem turn_incoming_ne_donor (f : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x) (liftEighty (turnProfile f))) :
    liftEighty p≠zeroDonorProfile := by
  intro he
  have hzero := donor_zero_of_lift_eq p he
  have h0 := h (0 : Time)
  have h1 := h (1 : Time)
  have h2 := h (2 : Time)
  change Step 0 (p 0) (x 0) (x 1)
    ⟨(f (0 : Block)).val,1,8+(f (0 : Block)).val⟩ at h0
  change Step 1 (p 1) (x 1) (x 2) ⟨1,0,0⟩ at h1
  change Step 2 (p 2) (x 2) (x 3) ⟨0,1,0⟩ at h2
  let g : Bit := ⟨(p 1).hi,by have hh := h1.1.2.1; omega⟩
  have hx0 : x 0=5*g.val+9*(f (0 : Block)).val :=
    (turnBoundaryStart (f (0 : Block)) g (p 0) (p 1) (p 2)
      (x 0) (x 1) (x 2) (x 3) rfl ⟨h0,h1,h2⟩).1
  rw [hzero] at h0
  have hlo := h0.2.2.2.1
  have hhi := h0.2.2.2.2.1
  have hem := h0.2.2.2.2.2.1
  change (x 0+1)/10=(f (0 : Block)).val at hlo
  change (x 0+1)/10=1 at hhi
  change (x 0+1)%10=8 at hem
  have hsum := Nat.mod_add_div (x 0+1) 10
  have hf : (f (0 : Block)).val=1 := by omega
  have hx17 : x 0=17 := by omega
  have hg := g.isLt
  omega

/-- One actual incoming Link into the low-second family also cannot have
the original donor as its source. Both original carry coordinates remain. -/
theorem low_second_incoming_ne_donor (z : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x)
      (liftEighty (turnBoundaryLowSecond z))) :
    liftEighty p≠zeroDonorProfile := by
  intro he
  have hzero := donor_zero_of_lift_eq p he
  have h0 := h (0 : Time)
  have h1 := h (1 : Time)
  have h2 := h (2 : Time)
  change Step 0 (p 0) (x 0) (x 1)
    ⟨(z (0 : Block)).val,0,5+(z (0 : Block)).val⟩ at h0
  change Step 1 (p 1) (x 1) (x 2) ⟨1,1,0⟩ at h1
  change Step 2 (p 2) (x 2) (x 3) ⟨1,0,9⟩ at h2
  have hx0 : x 0=9+9*(z (0 : Block)).val :=
    turnBoundaryLowStart (z (0 : Block)) (p 0) (p 1) (p 2)
      (x 0) (x 1) (x 2) (x 3) ⟨h0,h1,h2⟩
  rw [hzero] at h0
  have hhi := h0.2.2.2.2.1
  have hem := h0.2.2.2.2.2.1
  change x 0/10=1 at hhi
  change (x 0+1)%10=8 at hem
  have hb := (z (0 : Block)).isLt
  have hz : (z (0 : Block)).val=1 := by omega
  have hx18 : x 0=18 := by omega
  omega

#print axioms turn_incoming_ne_donor
#print axioms low_second_incoming_ne_donor
end Rec0Rotation.CompactRootTurnIncomingBoundary

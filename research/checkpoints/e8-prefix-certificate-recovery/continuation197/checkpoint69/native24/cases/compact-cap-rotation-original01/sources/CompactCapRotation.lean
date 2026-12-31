import CompactCutRotation
import CompactPeriodicHeadFootprint
import CompactRootPredecessor
import CompactFreeOddRootBridge
import Lean.PrivateName

/-! Rotate the SAME original lifted profiles and column. The inverse donor
shift is the accepted cut shift 44*u modulo 80, with its original epoch. -/
namespace Rec0Rotation.CompactCapRotation
open W20Spatial
open Rec0Rotation.CompactRootPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

macro "capRotationStepPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "capRotationLiftedStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.lifted_column_step))
macro "capRotationDonorFinite" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCutRotation
    `Rec0Rotation.CompactCutRotation.donorPort_rotation))
macro "capRotationDonorPeriod" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.donor_port_periodic))
macro "capRotationCutBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCutRotation
    `Rec0Rotation.CompactCutRotation.cutShift_lt))
macro "capRotationCutPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCutRotation
    `Rec0Rotation.CompactCutRotation.cutShift_phase))

def rotate80 {α : Type} (r : Nat) (p : Time80 → α) (t : Time80) : α :=
  p ⟨(t.val+r)%80, by omega⟩

/-- All three fields of each original Port and the SAME column are rotated
together. Both the eighty-step and 240-step wrap seams are retained. -/
theorem rotate80_link (r : Nat) (hr : r%4=0)
    (p q : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x) (liftEighty q)) :
    Link (liftEighty (rotate80 r p)) (liftEighty (rotate80 r x))
      (liftEighty (rotate80 r q)) := by
  intro i
  let a : Time80 := ⟨(i.val+r)%80, by omega⟩
  have hs :
      Step a.val (p a) (x a)
        (x ⟨(a.val+1)%80, by omega⟩) (q a) :=
    capRotationLiftedStep p q x h a
  have h0 : (i.val%80+r)%80 = (i.val+r)%80 := by omega
  have h1 : (((i.val+1)%240)%80+r)%80 =
      (((i.val+r)%80)+1)%80 := by omega
  have hp : ((i.val+r)%80)%4 = i.val%4 := by omega
  have hb := (capRotationStepPhase a.val (p a) (q a) (x a)
    (x ⟨(a.val+1)%80, by omega⟩)).mp hs
  apply (capRotationStepPhase i.val _ _ _ _).mpr
  simpa only [liftEighty,rotate80,W20Spatial.tick,a,h0,h1,hp] using hb

/-- The complementary accepted cut shift is a whole number of four-step
blocks, including cut zero where its reduced value is zero. -/
theorem inverse_cut_phase (u : Fin 20) :
    ((80-CompactCutRotation.cutShift u)%80)%4=0 := by
  have hb := capRotationCutBound u
  have hp := capRotationCutPhase u
  omega

/-- The inverse rotation identifies the full original Fin240 donor
profile, using its accepted eighty-periodicity for every port field. -/
theorem rotate80_donor_inverse (u : Fin 20) :
    liftEighty
      (rotate80 ((80-CompactCutRotation.cutShift u)%80)
        (fun t : Time80 => donorPort u.val t.val)) =
      CompactFreeOddRootBridge.zeroDonorProfile := by
  funext i
  have hb := capRotationCutBound u
  have hr :
      (((i.val%80+(80-CompactCutRotation.cutShift u)%80)%80+
        CompactCutRotation.cutShift u)%80) = i.val%80 := by omega
  have he : 80*(i.val/80)+i.val%80=i.val := by omega
  have hz : donorPort 0 i.val = donorPort 0 (i.val%80) := by
    simpa only [he] using
      (capRotationDonorPeriod 0 (i.val/80) (i.val%80))
  have hrot :
      donorPort u.val ((i.val%80+(80-CompactCutRotation.cutShift u)%80)%80) =
        donorPort 0
          (((i.val%80+(80-CompactCutRotation.cutShift u)%80)%80+
            CompactCutRotation.cutShift u)%80) :=
    capRotationDonorFinite u
      ⟨(i.val%80+(80-CompactCutRotation.cutShift u)%80)%80, by omega⟩
  rw [hr] at hrot
  change donorPort u.val
      ((i.val%80+(80-CompactCutRotation.cutShift u)%80)%80) =
    donorPort 0 i.val
  exact hrot.trans hz.symm

#print axioms rotate80_link
#print axioms inverse_cut_phase
#print axioms rotate80_donor_inverse
end Rec0Rotation.CompactCapRotation

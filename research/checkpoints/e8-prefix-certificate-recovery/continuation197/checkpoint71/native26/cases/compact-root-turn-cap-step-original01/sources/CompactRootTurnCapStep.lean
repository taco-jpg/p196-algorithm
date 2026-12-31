import CompactRootCapFramework
import CompactRootBoundarySeparation
import CompactRootTurnIncomingBoundary
import Lean.PrivateName

/-! The Turn case of the original minimal-cap induction.
Every cut is an index in the supplied SAME outward Link path. -/
namespace Rec0Rotation.CompactRootTurnCapStep
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootOneFourthLayer
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactRootBoundarySeparation
open Rec0Rotation.CompactRootTurnIncomingBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

macro "turnCapCases" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.turn_two_incoming_cases))
macro "turnCapLowIncoming" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.low_incoming))
macro "turnCapHighIncoming" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.high_incoming))
macro "turnCapHighNoIncoming" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.high_second_no_incoming))
macro "turnCapLowTwoIncoming" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootTurnMerge
    `Rec0Rotation.CompactRootTurnMerge.low_second_two_incoming))

theorem turn_safe_of_shorter (n : Nat) (hs : ShorterSafe n) (f : Block → Bit) :
    Safe (turnProfile f) n := by
  intro P X hzero hpath
  by_cases hn0 : n=0
  · subst n
    rw [hzero]
    exact turn_profile_ne_donor f
  have h1 : Link (liftEighty (P 1)) (liftEighty (X 0))
      (liftEighty (turnProfile f)) := by
    simpa only [hzero] using hpath 0 (by omega)
  by_cases hn1 : n=1
  · subst n
    exact turn_incoming_ne_donor f (P 1) (X 0) h1
  have h2 : Link (liftEighty (P 2)) (liftEighty (X 1))
      (liftEighty (P 1)) := hpath 1 (by omega)
  rcases turnCapCases f (P 1) (P 2) (X 0) (X 1) h1 h2 with hm|hl|hh
  · exact terminal_ne_of_shorter n 1 P X hs (by omega) (by omega)
      (by rw [hm]; exact Core.merge) hpath
  · have h2low := h2
    rw [hl] at h2low
    rcases turnCapLowIncoming (P 2) (X 1) h2low with ⟨z,hz⟩
    by_cases hn2 : n=2
    · subst n
      rw [hz]
      exact low_second_ne_donor z
    have h3 : Link (liftEighty (P 3)) (liftEighty (X 2))
        (liftEighty (P 2)) := hpath 2 (by omega)
    have h3low := h3
    rw [hz] at h3low
    by_cases hn3 : n=3
    · subst n
      exact low_second_incoming_ne_donor z (P 3) (X 2) h3low
    have h4 : Link (liftEighty (P 4)) (liftEighty (X 3))
        (liftEighty (P 3)) := hpath 3 (by omega)
    have hb := turnCapLowTwoIncoming z (P 3) (P 4) (X 2) (X 3) h3low h4
    exact terminal_ne_of_shorter n 3 P X hs (by omega) (by omega)
      (by rw [hb]; exact Core.branchOne) hpath
  · have h2high := h2
    rw [hh] at h2high
    rcases turnCapHighIncoming (P 2) (X 1) h2high with ⟨z,v,hzv⟩
    by_cases hn2 : n=2
    · subst n
      rw [hzv]
      exact high_second_ne_donor z v
    have h3 : Link (liftEighty (P 3)) (liftEighty (X 2))
        (liftEighty (P 2)) := hpath 2 (by omega)
    rw [hzv] at h3
    exact False.elim (turnCapHighNoIncoming z v (P 3) (X 2) h3)

#print axioms turn_safe_of_shorter
end Rec0Rotation.CompactRootTurnCapStep

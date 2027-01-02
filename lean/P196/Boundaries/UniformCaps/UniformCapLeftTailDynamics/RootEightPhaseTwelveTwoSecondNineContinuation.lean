import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwelveTwoSecondNineOneExclusion
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveZeroTwoFollowing
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineFiveSixSources
import Lean.PrivateName

/-! Join the earlier J0/J2 rows to the later same-word six-row source.
Every premise and complete producer from the accepted J1 exclusion stays. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace
open PhaseTwelveTwoSecondNineOneExclusion
open PhaseThirtyFiveZeroTwoFollowing PhaseThirtyNineFiveSixSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwelveTwoSecondNineContinuation

macro "ffba_second9_existing_second_five" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwelveTwoSecondNineOneExclusion
    `UniformCapLeftTailDynamics.PhaseTwelveTwoSecondNineOneExclusion.second_nine_forces_five))

abbrev SecondNineContinuationTrace (Q : Nat → List Nat) : Prop :=
  SecondNineTwoSidedTrace Q ∧ ZeroTwoFollowingTrace Q ∧
    FiveSixSecondRows ((Q 39).tail.headD 0)
      (exitCarry (Q 39).tail.tail.reverse 1)
      ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
      ((Q 43).tail.headD 0) ∧
    ((Q 35).tail.tail.headD 0=0 ∨ (Q 35).tail.tail.headD 0=2) ∧
    ((Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6) ∧
    ((Q 35).tail.tail.headD 0=0 →
      exitCarry (Q 35).tail.tail.tail.reverse 1=0) ∧
    ((Q 35).tail.tail.headD 0=2 →
      (exitCarry (Q 35).tail.tail.tail.reverse 1=0 ∧
        exitCarry (Q 37).tail.tail.tail.reverse 0=1) ∨
      (exitCarry (Q 35).tail.tail.tail.reverse 1=1 ∧
        exitCarry (Q 37).tail.tail.tail.reverse 0=0))

/-- The four earlier rows and six later rows refer to the SAME Q39 cell.
Neither conditional source is replaced by an independent witness. -/
theorem returning_phase12_two_second9_complete_continuation
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    SecondNineContinuationTrace Q := by
  have hprior := returning_phase12_two_second9_zero_or_two Q h P hrow12 h9
  have hbase := hprior.1.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc⟩ := hbase
  have h5 := ffba_second9_existing_second_five Q hc h9
  have hmid := returning_phase35_five_zero_two_following_rows Q h h5 hprior.2
  have hp56 := hmid.2.2.2.1
  have hlate := returning_phase39_five_six_second_sources Q h
    hprior.1.2.1.2.2.1 hp56
  exact ⟨hprior.1,hmid.2.2.1,hlate.2.2,hprior.2,hp56,
    hmid.2.2.2.2.1,hmid.2.2.2.2.2⟩

private theorem five_six_ranges (p t y u k : Nat)
    (hr : FiveSixSecondRows p t y u k) :
    4≤y ∧ y≤7 ∧ 2≤k ∧ k≤7 := by
  rcases hr with
    ⟨_,_,rfl,_,rfl⟩|⟨_,_,rfl,_,rfl⟩|⟨_,_,rfl,_,rfl⟩|
    ⟨_,_,rfl,_,rfl⟩|⟨_,_,rfl,_,rfl⟩|⟨_,_,rfl,_,rfl⟩ <;> decide

/-- Compact actual-cell bounds retain the complete joined trace. -/
theorem returning_phase12_two_second9_late_second_bounds
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    SecondNineContinuationTrace Q ∧
      4≤(Q 41).tail.headD 0 ∧ (Q 41).tail.headD 0≤7 ∧
      2≤(Q 43).tail.headD 0 ∧ (Q 43).tail.headD 0≤7 := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  exact ⟨ht,five_six_ranges _ _ _ _ _ ht.2.2.1⟩

#print axioms returning_phase12_two_second9_complete_continuation
#print axioms returning_phase12_two_second9_late_second_bounds
end PhaseTwelveTwoSecondNineContinuation
end UniformCapLeftTailDynamics

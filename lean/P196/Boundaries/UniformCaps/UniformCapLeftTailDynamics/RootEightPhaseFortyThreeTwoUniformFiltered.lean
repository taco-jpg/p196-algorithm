import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyNineFiftyTwoHeadRows
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSevenOpening

/-! Apply the uniform actual-head filter to the original K2 arm.
Both complete producers remain in the result. The additional phase49
head7 premise of the conditional opening theorem is discharged here. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFiftyHeadExclusion
open PhaseFiftyOneFiftyThreeComplete PhaseFortyNineFiftyTwoHeadRows
open PhaseFortyThreeTwoLaterHeads PhaseFortyThreeTwoSevenOpening
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoUniformFiltered

private theorem two_later_uniform_heads
    (r a b z k n c s e : Nat)
    (htwo : TwoLaterRows r a b z k)
    (huniform : FortyNineFiftyTwoRows z k n c s e) :
    r=0 ∧ a=12 ∧ b=5 ∧ z=7 ∧ k=0 ∧
      n=15 ∧ c=7 ∧ s=1 ∧ e=15 := by
  rcases htwo with ht|ht|ht <;>
    rcases huniform with hg|hg|hg|hg <;> omega

/-- All head and following-carry coordinates are literal fields of Q.
In particular Q49.head is not Q49.tail.head. -/
abbrev TwoUniformPorts (Q : Nat → List Nat) : Prop :=
  exitCarry (Q 47).tail.reverse 1=0 ∧
    (Q 47).headD 0=12 ∧ (Q 48).headD 0=5 ∧
    (Q 49).headD 0=7 ∧ exitCarry (Q 49).tail.reverse 0=0 ∧
    (Q 50).headD 0=15 ∧ (Q 51).headD 0=7 ∧
    exitCarry (Q 51).tail.reverse 1=1 ∧ (Q 52).headD 0=15

/-- The entire conditional opening producer and the entire uniform
producer are retained; terminal10/4/16/14 and all actual words survive. -/
abbrev TwoUniformFilteredTrace (Q : Nat → List Nat) : Prop :=
  TwoSevenOpeningTrace Q ∧
    (Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
      FiftyOneFiftyThreeTrace Q ∧ FortyNineFiftyTwoTrace Q) ∧
    TwoUniformPorts Q

/-- No extra phase49 head assumption is required. The same actual
Q49 coordinates discharge it before the complete opening theorem is used. -/
theorem returning_phase43_two_uniform_filtered
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoUniformFilteredTrace Q := by
  have htwo : TwoLaterCompleteTrace Q :=
    returning_phase43_two_later_heads Q h hsix hp hk2
  have huniform := returning_phase49_fiftytwo_head_rows Q h
  have hports : TwoUniformPorts Q :=
    two_later_uniform_heads
      (exitCarry (Q 47).tail.reverse 1)
      ((Q 47).headD 0) ((Q 48).headD 0) ((Q 49).headD 0)
      (exitCarry (Q 49).tail.reverse 0) ((Q 50).headD 0)
      ((Q 51).headD 0) (exitCarry (Q 51).tail.reverse 1)
      ((Q 52).headD 0)
      htwo.2.2.2.2.2.2.2 huniform.2.2.2.2
  have h49 : (Q 49).headD 0=7 := hports.2.2.2.1
  have hopen :=
    returning_phase43_two_phase49_seven_opening Q h hsix hp hk2 h49
  exact ⟨hopen,huniform,hports⟩

/-- Preserve the original terminal2/second9 continuation in full.
This refines its actual K2 arm without an additional phase49 hypothesis. -/
theorem returning_phase12_two_second9_two_uniform_filtered
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧ TwoUniformFilteredTrace Q := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  exact ⟨ht,returning_phase43_two_uniform_filtered Q h
    ht.1.2.1.2.2.1 ht.2.2.2.2.1 hk2⟩

#print axioms returning_phase43_two_uniform_filtered
#print axioms returning_phase12_two_second9_two_uniform_filtered
end PhaseFortyThreeTwoUniformFiltered
end UniformCapLeftTailDynamics

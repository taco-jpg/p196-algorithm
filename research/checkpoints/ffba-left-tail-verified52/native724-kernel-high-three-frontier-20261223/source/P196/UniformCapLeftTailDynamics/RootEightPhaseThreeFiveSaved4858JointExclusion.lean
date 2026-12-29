import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeSaved4858SourceZeroActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveSaved4858Entrance

/-! Joint Q3/Q5 prefix exclusion using the SAME original Q3 suffix.
The complete original Q1 cover forces its reverse-inlet1 carry to0;
the phase4 forward entrance forces that identical carry to1.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseOneThreeSameWordPredecessor ClosingOpeningSameWordPredecessor
open PhaseOneThreeSaved4858PrefixCover
open PhaseOneThreeSaved4858SourceZeroActual PhaseThreeFiveSaved4858Entrance
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThreeFiveSaved4858JointExclusion

theorem phase3_phase5_saved4858_joint_prefix_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hThree : (Q 3).take 10=saved4858EntranceThree)
    (hFive : (Q 5).take 10=saved4858EntranceFive) :
    False := by
  have hTarget : (Q 3).take 10=query4858Target := by
    simpa only [query4858Target,saved4858EntranceThree] using hThree
  have hZero := (phase3_saved4858_source_zero Q B n hParent hTarget).2.2
  have hOne :=
    (saved4858_entrance_source_one Q B n hParent.1 hThree hFive).2.2.2
  omega

theorem closing_phase3_phase5_saved4858_joint_prefix_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hThree : (Q 3).take 10=saved4858EntranceThree)
    (hFive : (Q 5).take 10=saved4858EntranceFive) :
    False := by
  exact phase3_phase5_saved4858_joint_prefix_impossible
    Q B n hWhole.1.1 hThree hFive

#print axioms phase3_phase5_saved4858_joint_prefix_impossible
#print axioms closing_phase3_phase5_saved4858_joint_prefix_impossible

end PhaseThreeFiveSaved4858JointExclusion
end UniformCapLeftTailDynamics

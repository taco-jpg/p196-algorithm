import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourThreeTwoSevenExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixThreeTwoSevenShapes
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! The remaining common phase6 head3 branch is impossible on the SAME Q.
The existing phase6 forcing is combined with its original earlier phase4.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseThreeFiveSameWordPredecessor ClosingOpeningSameWordPredecessor
open B581PhaseFourThreeTwoSevenCut B581PhaseFourThreeTwoSevenExclusion
open B581PhaseSixThreeTwoSevenShapes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourThreeTwoSevenSameWord

theorem three_five_three_two_seven_shapes_impossible
    (Q : Nat → List Nat) (X : List Nat)
    (hThree : ThreeFiveSameWordData Q)
    (hQ5 : Q 5=3::2::7::X)
    (hShapes : PhaseSixThreeTwoSevenShapes X) :
    False := by
  obtain ⟨G,hQ3,hCut⟩ :=
    three_five_three_two_seven_complete_cut Q X hThree hQ5
  rcases hShapes with ⟨T,hWord⟩ | ⟨T,hWord⟩ | ⟨T,hWord⟩
  · have hZero : PhaseFourThreeTwoSevenResidual G (10::13::0::T) := by
      simpa only [hWord] using hCut
    exact phase4_three_two_seven_ten_thirteen_small_impossible
      G T 0 (by decide) hZero
  · have hFour : PhaseFourThreeTwoSevenResidual G (10::13::4::T) := by
      simpa only [hWord] using hCut
    exact phase4_three_two_seven_ten_thirteen_small_impossible
      G T 4 (by decide) hFour
  · have hFifteen : PhaseFourThreeTwoSevenResidual G (15::7::T) := by
      simpa only [hWord] using hCut
    exact phase4_three_two_seven_fifteen_seven_impossible G T hFifteen

theorem closing_phase6_three_two_seven_branch_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (X Z : List Nat)
    (hZ : Z≠[])
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ5 : Q 5=3::2::7::X)
    (hState : Terminal16State (X++[10,13]) 7)
    (hMap : AlignedPaddedState X (7::8::8::Z) 0 1 0 6 2 1) :
    False := by
  have hThree : ThreeFiveSameWordData Q := hWhole.1.1.1.2.2
  have hShapes :=
    phase6_terminal_seven_seven_eight_eight X Z hZ hState hMap
  exact three_five_three_two_seven_shapes_impossible Q X hThree hQ5 hShapes

#print axioms three_five_three_two_seven_shapes_impossible
#print axioms closing_phase6_three_two_seven_branch_impossible
end B581PhaseFourThreeTwoSevenSameWord
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeSixthFourExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeSixthSameWord

/-! Actual raw3 Q9 prefix[15,13,10,10,10,8] on the SAME Q/B/n.
All earlier source records and the complete residual map are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor
open B537Q9FourCellRigidity B537Q9RawThreeFifthSameWord
open B537Q9RawThreeSixthSameWord B537Q9RawThreeSixthFourExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawThreeSixthEightSameWord

def Q9RawThreeSixthEightResidual (X R : List Nat) : Prop :=
  ∃ A, X=15::13::10::10::10::8::A ∧ bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) ∧
    exitCarry A.reverse 1=1 ∧ Terminal16State (A++[16,16]) 4 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
      1 1 (8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
      17::12::11::(R++[10])

theorem closing_q11_raw_three_sixth_eight
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,4,3,10,17,12,11]) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) 2 ∧
      Q9RawThreeFifthResidual (Q 9) ((Q 11).drop 6) ∧
      Q9RawThreeSixthResidual (Q 9) ((Q 11).drop 9) ∧
      Q9RawThreeSixthEightResidual (Q 9) ((Q 11).drop 9) := by
  have hOld := closing_q11_raw_three_sixth Q B n hWhole hPrefix
  have hFour := hOld.2.1
  have hFifth := hOld.2.2.1
  have hSixth := hOld.2.2.2
  obtain ⟨U,hSource,hCases⟩ := hOld.2.2.2
  obtain ⟨A,hEight,hA,hImage,hReverse,hTerminal,hMap⟩ :=
    complete_raw_three_sixth_eight U ((Q 11).drop 9) hCases
  have hWord : Q 9=15::13::10::10::10::8::A := by
    simpa only [hEight] using hSource
  exact ⟨hWhole,hFour,hFifth,hSixth,A,hWord,hA,hImage,hReverse,hTerminal,hMap⟩

#print axioms closing_q11_raw_three_sixth_eight
end B537Q9RawThreeSixthEightSameWord
end UniformCapLeftTailDynamics

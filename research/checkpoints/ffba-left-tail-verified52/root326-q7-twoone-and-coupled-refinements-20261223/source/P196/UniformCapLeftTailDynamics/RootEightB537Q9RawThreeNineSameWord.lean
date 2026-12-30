import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeFourteenSixEight
import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeSixthEightSameWord

/-! Actual raw3 Q9 nine-cell prefix on the SAME original Q/B/n.
The complete map after source cut9 is retained with its actual image port.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor
open B537Q9FourCellRigidity B537Q9RawThreeFifthSameWord
open B537Q9RawThreeSixthSameWord B537Q9RawThreeSixthEightSameWord
open B537Q9RawThreeFourteenSixEight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawThreeNineSameWord

def Q9RawThreeNineResidual (X R : List Nat) : Prop :=
  ∃ V, X=15::13::10::10::10::8::14::6::8::V ∧ bounded V ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) ∧
    exitCarry V.reverse 1=0 ∧ Terminal16State (V++[16,16]) 1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 1 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 1) 4=R++[10]

theorem closing_q11_raw_three_nine
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,4,3,10,17,12,11]) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) 2 ∧
      Q9RawThreeFifthResidual (Q 9) ((Q 11).drop 6) ∧
      Q9RawThreeSixthResidual (Q 9) ((Q 11).drop 9) ∧
      Q9RawThreeSixthEightResidual (Q 9) ((Q 11).drop 9) ∧
      Q9RawThreeNineResidual (Q 9) ((Q 11).drop 9) := by
  have hOld := closing_q11_raw_three_sixth_eight Q B n hWhole hPrefix
  have hFour := hOld.2.1
  have hFifth := hOld.2.2.1
  have hSixth := hOld.2.2.2.1
  have hEight := hOld.2.2.2.2
  obtain ⟨A,hSource,hA,hImage,hReverse,hTerminal,hMap⟩ := hOld.2.2.2.2
  have hRest : (Q 11).drop 9++[10]≠[] := by
    intro hz
    have hLength := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  obtain ⟨V,hAV,hV,hVImage,hVReverse,hVTerminal,hVMap⟩ :=
    complete_fourteen_six_eight_rigidity A ((Q 11).drop 9++[10])
      hRest hA hImage hReverse hTerminal hMap
  have hWord : Q 9=15::13::10::10::10::8::14::6::8::V := by
    simpa only [hAV] using hSource
  exact ⟨hWhole,hFour,hFifth,hSixth,hEight,V,hWord,hV,hVImage,
    hVReverse,hVTerminal,hVMap⟩

#print axioms closing_q11_raw_three_nine
end B537Q9RawThreeNineSameWord
end UniformCapLeftTailDynamics

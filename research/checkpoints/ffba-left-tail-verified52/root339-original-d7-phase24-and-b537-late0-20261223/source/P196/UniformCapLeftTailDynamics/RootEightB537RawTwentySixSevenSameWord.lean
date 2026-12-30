import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixSeventeenFifteenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawTwentySixSeven

/-! Preserve the SAME original raw26 whole parent and all earlier cuts,
then attach the exact next-source9/14 alternatives.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open B537Q9FourCellRigidity B537Q9RawTwentySixSixSameWord
open B537RawTwentySixSeventeenFifteenSameWord B537Q9RawTwentySixSeven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixSevenSameWord

def SevenResidual (X R : List Nat) : Prop :=
  ∃ A, X=15::13::10::12::17::15::A ∧ SevenCases A (R++[10])

theorem closing_q11_raw_twenty_six_seven
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,8,13,10,3,7,12]) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) 6 ∧
      SixResidual (Q 9) ((Q 11).drop 9) ∧
      SeventeenFifteenResidual (Q 9) ((Q 11).drop 9) ∧
      SevenResidual (Q 9) ((Q 11).drop 9) := by
  have hOld := closing_q11_raw_twenty_six_seventeen_fifteen Q B n hWhole hPrefix
  have hSaved := hOld.2.2.2
  obtain ⟨A,hWord,hA,hAImage,hAr,hATerminal,hAMap⟩ := hSaved
  have hCases := phase10_raw_twenty_six_seven A ((Q 11).drop 9++[10])
    hA hAImage hAr hATerminal hAMap
  exact ⟨hWhole,hOld.2.1,hOld.2.2.1,hOld.2.2.2,A,hWord,hCases⟩

#print axioms closing_q11_raw_twenty_six_seven
end B537RawTwentySixSevenSameWord
end UniformCapLeftTailDynamics

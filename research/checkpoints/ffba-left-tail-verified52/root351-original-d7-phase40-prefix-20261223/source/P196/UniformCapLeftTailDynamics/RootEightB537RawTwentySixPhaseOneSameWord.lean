import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixPhaseThreeFiveSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoTenTwelveEightFive
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! Attach the exact phase1 alternatives to the SAME raw26 whole parent.
The actual phase2 image reverse0 and the stronger closing-derived
Q1++[10] terminal state are used directly.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseOneThreeSameWordPredecessor
open B537Q9FourCellRigidity B537Q9RawTwentySixSixSameWord
open B537RawTwentySixSeventeenFifteenSameWord B537RawTwentySixPhaseSevenSameWord
open B537PhaseSixThirteenTwelveSixteen B537PhaseFourThreeSevenThirteenNine
open B537RawTwentySixPhaseThreeFiveSameWord B537PhaseTwoTenTwelveEightFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixPhaseOneSameWord

theorem closing_q3_ten_twelve_eight_five_phase1
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 3).take 4=[10,12,8,5]) :
    ClosingOpeningWholeState Q B n ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) := by
  have hData : OneThreeSameWordData Q := hWhole.1.1.2.2
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) := by
    simpa only [hData.alignment] using hData.two_bounded
  have hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).reverse 0=0 := by
    simpa only [hData.alignment] using hData.image_reverse
  have hQ3Word : Q 3=10::12::8::5::(Q 3).drop 4 := by
    simpa only [hPrefix,List.cons_append,List.nil_append] using
      (List.take_append_drop 4 (Q 3)).symm
  have hQ3Padded : Q 3++[16]=10::12::8::5::((Q 3).drop 4++[16]) := by
    simpa only [List.cons_append] using
      congrArg (fun L : List Nat => L++[16]) hQ3Word
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) 0 0 4 8=
      10::12::8::5::((Q 3).drop 4++[16]) :=
    hData.same_one_three_map.trans hQ3Padded
  have hRest : (Q 3).drop 4++[16]≠[] := by
    intro hz
    have hLength := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  have hRaw := phase2_ten_twelve_eight_five_four
    (Q 1) ((Q 3).drop 4++[16]) hRest hData.one_bounded hImage
    hData.one_forward hData.one_reverse hImageReverse
    hWhole.2.one_short_terminal hCut
  exact ⟨hWhole,hRaw⟩

theorem closing_q11_raw_twenty_six_phase1_phase3_phase5
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,8,13,10,3,7,12]) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) 6 ∧
      SixResidual (Q 9) ((Q 11).drop 9) ∧
      SeventeenFifteenResidual (Q 9) ((Q 11).drop 9) ∧
      RawTwentySixPhaseSevenResidual Q ∧
      PhaseSixFourResidual (Q 5) ((Q 7).drop 4++[4]) ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) := by
  have hOld := closing_q11_raw_twenty_six_phase3_phase5 Q B n hWhole hPrefix
  have hThreeSaved := hOld.2.2.2.2.2.2
  obtain ⟨A,hWord,_,_,_,_,_⟩ := hThreeSaved
  have hQ3Prefix : (Q 3).take 4=[10,12,8,5] := by
    rw [hWord]
    rfl
  have hOne := (closing_q3_ten_twelve_eight_five_phase1 Q B n hWhole hQ3Prefix).2
  exact ⟨hWhole,hOld.2.1,hOld.2.2.1,hOld.2.2.2.1,hOld.2.2.2.2.1,
    hOld.2.2.2.2.2.1,hOld.2.2.2.2.2.2,hOne⟩

#print axioms closing_q3_ten_twelve_eight_five_phase1
#print axioms closing_q11_raw_twenty_six_phase1_phase3_phase5
end B537RawTwentySixPhaseOneSameWord
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightB581CommonPhaseFourHead
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoSourceSixExclusion

/-! The SAME phase4 heads exclude the phase2 source-six arm.
The common B581 predecessor therefore has Q1 prefix13,16,7,0,2.
The complete residual scans and all six phase6 cases remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open B581PhaseSixSevenTwelveSeven B581CommonPhaseTwoZeroSameWord
open B581CommonPhaseFourHead B581PhaseTwoZeroArmFourCut B581PhaseTwoSourceSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581CommonPhaseTwoSourceTwoSameWord

def B581CommonPhaseTwoSourceTwoResidual (Q : Nat → List Nat) (c : Nat) : Prop :=
  ∃ X H E, Q 5=7::12::7::5::3::X ∧
    PhaseSixSevenTwelveSevenResidual (5::3::X) ((Q 7).drop 8) c ∧
    PhaseSixSevenTwelveSevenCases (5::3::X) ((Q 7).drop 8) c ∧
    Q 3=12::12::10::6::4::H ∧ Terminal16State H 4 ∧
    AlignedPaddedState H (X++[10]) 0 1 1 10 4 1 ∧
    exitCarry (aligned H 0 1).reverse 1=0 ∧
    paddedScan (aligned H 0 1) 1 1 9 4=X++[10] ∧
    CommonPhaseFourHead H ∧ Q 1=13::16::7::0::2::E ∧
    exitCarry E 0=0 ∧ Terminal16State (E++[10]) 2 ∧
    AlignedPaddedState E (H++[16]) 0 0 0 4 8 0 ∧
    paddedScan (aligned E 0 0) 0 0
      (4+exitCarry (aligned E 0 0).reverse 0) 8=H++[16]

theorem closing_q7_common_phase2_source_two
    (Q : Nat → List Nat) (B : List Nat) (n c : Nat)
    (hc : c=2 ∨ c=6)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ7Eight : (Q 7).take 8=[8,11,10,7,8,8,1,c]) :
    ClosingOpeningWholeState Q B n ∧ B581CommonPhaseTwoZeroResidual Q c ∧
      B581CommonPhaseTwoSourceTwoResidual Q c := by
  have hEarlier := closing_q7_common_phase2_zero Q B n c hc hWhole hQ7Eight
  have hZero := hEarlier.2.2.2
  obtain ⟨X,H,A,hQ5,hResidual,hSix,hQ3,hHState,hHMap,hHImage,hHScan,
    hQ1,hAForward,hAState,hAMap,hAScan⟩ := hZero
  have hHead : CommonPhaseFourHead H :=
    common_phase4_head_from_six_cases Q B X H n c hWhole hQ5 hQ3
      hHState hHMap hHImage hHScan hSix
  have hCut := phase2_zero_arm_target_four_complete_cut A H hAForward hAState
    (by simpa only [List.cons_append] using hAMap)
    (by simpa only [List.cons_append] using hAScan)
  refine ⟨hWhole,hEarlier.2.2.2,?_⟩
  rcases hCut with ⟨E,hAWord,hEForward,hEState,hEMap,hEScan⟩ |
    ⟨E,hAWord,hEForward,hEState,hEMap,hEScan⟩
  · have hQ1Final : Q 1=13::16::7::0::2::E := by
      simpa only [hAWord] using hQ1
    exact ⟨X,H,E,hQ5,hResidual,hSix,hQ3,hHState,hHMap,hHImage,hHScan,
      hHead,hQ1Final,hEForward,hEState,hEMap,hEScan⟩
  · rcases hHead with ⟨J,hHWord,hJReverse⟩ | ⟨T,hHWord⟩
    · exact False.elim
        (phase2_source_six_target_ten_reverse_zero_impossible E J hEState
          (by simpa only [hHWord,List.cons_append] using hEMap)
          (by simpa only [hHWord,List.cons_append] using hEScan)
          hJReverse)
    · exact False.elim
        (phase2_source_six_target_twelve_eleven_impossible E T hEState
          (by simpa only [hHWord,List.cons_append] using hEMap)
          (by simpa only [hHWord,List.cons_append] using hEScan))

#print axioms closing_q7_common_phase2_source_two
end B581CommonPhaseTwoSourceTwoSameWord
end UniformCapLeftTailDynamics

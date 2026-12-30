import P196.UniformCapLeftTailDynamics.RootEightB581CommonPhaseTwoSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoFourArmZeroTransport

/-! The four-arm phase2 source conflicts with the SAME phase4 target4.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open B581CommonCoupledSameWord B581PhaseSixSevenTwelveSeven
open B581CommonPhaseTwoSameWord B581PhaseTwoTwelveTwelveTenSixSameWord
open B581PhaseTwoFourArmZeroTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581CommonPhaseTwoZeroSameWord

def B581CommonPhaseTwoZeroResidual (Q : Nat → List Nat) (c : Nat) : Prop :=
  ∃ X H A, Q 5=7::12::7::5::3::X ∧
    PhaseSixSevenTwelveSevenResidual (5::3::X) ((Q 7).drop 8) c ∧
    PhaseSixSevenTwelveSevenCases (5::3::X) ((Q 7).drop 8) c ∧
    Q 3=12::12::10::6::4::H ∧ Terminal16State H 4 ∧
    AlignedPaddedState H (X++[10]) 0 1 1 10 4 1 ∧
    exitCarry (aligned H 0 1).reverse 1=0 ∧
    paddedScan (aligned H 0 1) 1 1 9 4=X++[10] ∧
    Q 1=13::16::7::0::A ∧ exitCarry A 0=0 ∧
    Terminal16State (A++[10]) 0 ∧
    AlignedPaddedState A ((4::H)++[16]) 0 0 0 0 8 0 ∧
    paddedScan (aligned A 0 0) 0 0
      (exitCarry (aligned A 0 0).reverse 0) 8=(4::H)++[16]

theorem closing_q7_common_phase2_zero
    (Q : Nat → List Nat) (B : List Nat) (n c : Nat)
    (hc : c=2 ∨ c=6)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ7Eight : (Q 7).take 8=[8,11,10,7,8,8,1,c]) :
    ClosingOpeningWholeState Q B n ∧ B581CommonCoupledResidual Q c ∧
      B581CommonPhaseTwoResidual Q c ∧ B581CommonPhaseTwoZeroResidual Q c := by
  have hEarlier := closing_q7_common_phase2_phase4 Q B n c hc hWhole hQ7Eight
  obtain ⟨X,H,hQ5,hResidual,hSix,hQ3,hHState,hHMap,hHImage,hHScan,hPhase2⟩ :=
    hEarlier.2.2
  refine ⟨hWhole,hEarlier.2.1,hEarlier.2.2,?_⟩
  rcases hPhase2 with ⟨A,hQ1,hAForward,hAState,hAMap,hAScan⟩ |
    ⟨A,hQ1,hAForward,hAState,hAMap,hAImage,hAScan⟩
  · exact ⟨X,H,A,hQ5,hResidual,hSix,hQ3,hHState,hHMap,hHImage,hHScan,
      hQ1,hAForward,hAState,hAMap,hAScan⟩
  · obtain ⟨E,F,hAWord,hTarget,_,_,_,_⟩ :=
      phase2_terminal_four_positive_zero_transport A (4::H)
        hAState hAMap hAImage hAScan
    have hBad : (4 : Nat)=0 := (List.cons.inj hTarget).1
    omega

#print axioms closing_q7_common_phase2_zero
end B581CommonPhaseTwoZeroSameWord
end UniformCapLeftTailDynamics

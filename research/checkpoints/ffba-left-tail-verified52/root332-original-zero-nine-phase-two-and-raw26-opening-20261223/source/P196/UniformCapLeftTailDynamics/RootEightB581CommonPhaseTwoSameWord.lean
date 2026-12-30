import P196.UniformCapLeftTailDynamics.RootEightB581CommonCoupledSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourTargetThreeCut
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoTwelveTwelveTenSixSameWord

/-! The SAME phase2 and phase4 residual after the common cut.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open B581CommonCoupledSameWord B581PhaseSixSevenTwelveSeven
open B581PhaseFourTargetThreeCut B581PhaseTwoTwelveTwelveTenSixSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581CommonPhaseTwoSameWord

def B581CommonPhaseTwoResidual (Q : Nat → List Nat) (c : Nat) : Prop :=
  ∃ X H, Q 5=7::12::7::5::3::X ∧
    PhaseSixSevenTwelveSevenResidual (5::3::X) ((Q 7).drop 8) c ∧
    PhaseSixSevenTwelveSevenCases (5::3::X) ((Q 7).drop 8) c ∧
    Q 3=12::12::10::6::4::H ∧ Terminal16State H 4 ∧
    AlignedPaddedState H (X++[10]) 0 1 1 10 4 1 ∧
    exitCarry (aligned H 0 1).reverse 1=0 ∧
    paddedScan (aligned H 0 1) 1 1 9 4=X++[10] ∧
    PhaseTwoTwelveTwelveTenSixData (Q 1) (4::H)

theorem closing_q7_common_phase2_phase4
    (Q : Nat → List Nat) (B : List Nat) (n c : Nat)
    (hc : c=2 ∨ c=6)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ7Eight : (Q 7).take 8=[8,11,10,7,8,8,1,c]) :
    ClosingOpeningWholeState Q B n ∧ B581CommonCoupledResidual Q c ∧
      B581CommonPhaseTwoResidual Q c := by
  have hOld := closing_q7_eight_eleven_ten_coupled_residual Q B n c hc hWhole hQ7Eight
  obtain ⟨Y,D,hQ5,hResidual,hSix,hQ3,hDState,hDMap,hDScan⟩ := hOld.2
  obtain ⟨X,hY⟩ : ∃ X, Y=3::X := by
    rcases hResidual with ⟨K,hWord,_,_,_⟩ | ⟨K,hWord,_,_,_,_⟩
    · have h : 5::Y=5::3::10::9::K := by
        simpa only [List.cons_append,List.nil_append] using hWord
      exact ⟨10::9::K,(List.cons.inj h).2⟩
    · have h : 5::Y=5::3::15::9::K := by
        simpa only [List.cons_append,List.nil_append] using hWord
      exact ⟨15::9::K,(List.cons.inj h).2⟩
  have hQ5Final : Q 5=7::12::7::5::3::X := by
    simpa only [hY] using hQ5
  have hResidualX : PhaseSixSevenTwelveSevenResidual
      (5::3::X) ((Q 7).drop 8) c := by simpa only [hY] using hResidual
  have hSixX : PhaseSixSevenTwelveSevenCases
      (5::3::X) ((Q 7).drop 8) c := by simpa only [hY] using hSix
  have hMap : AlignedPaddedState D (3::(X++[10])) 0 1 1 4 4 0 := by
    simpa only [hY,List.cons_append] using hDMap
  have hScan : paddedScan (aligned D 0 1) 1 1
      (3+exitCarry (aligned D 0 1).reverse 1) 4=3::(X++[10]) := by
    simpa only [hY,List.cons_append] using hDScan
  obtain ⟨H,hDWord,hHState,hHMap,hHImage,hHScan⟩ :=
    phase4_terminal_zero_target_three_cut D (X++[10]) (by simp)
      hDState hMap hScan
  have hQ3Final : Q 3=12::12::10::6::4::H := by
    simpa only [hDWord] using hQ3
  have hPhase2 := (closing_q3_twelve_twelve_ten_six_phase2_cut
    Q B n (4::H) hWhole hQ3Final).2
  exact ⟨hWhole,hOld.2,
    ⟨X,H,hQ5Final,hResidualX,hSixX,hQ3Final,hHState,hHMap,hHImage,hHScan,hPhase2⟩⟩

#print axioms closing_q7_common_phase2_phase4
end B581CommonPhaseTwoSameWord
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixCommonSameWord
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixThreeTwoThreeBranchExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourThreeTwoSevenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourSevenTwelveSevenFiveCut
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixSevenTwelveSeven

/-! Compose the three disjoint branches on the SAME whole parent.
The surviving phase6 cover is coupled to its actual earlier phase4 map.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open PhaseThreeFiveSameWordPredecessor B581PhaseSixCommonSameWord
open PhaseSixThreeTwoThreeBranchExclusion B581PhaseFourThreeTwoSevenSameWord
open B581PhaseFourSevenTwelveSevenFiveCut B581PhaseSixSevenTwelveSeven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581CommonCoupledSameWord

def B581CommonCoupledResidual (Q : Nat → List Nat) (c : Nat) : Prop :=
  ∃ X D, Q 5=7::12::7::5::X ∧
    PhaseSixSevenTwelveSevenResidual (5::X) ((Q 7).drop 8) c ∧
    PhaseSixSevenTwelveSevenCases (5::X) ((Q 7).drop 8) c ∧
    Q 3=12::12::10::6::D ∧ Terminal16State D 0 ∧
    AlignedPaddedState D (X++[10]) 0 1 1 4 4 0 ∧
    paddedScan (aligned D 0 1) 1 1
      (3+exitCarry (aligned D 0 1).reverse 1) 4=X++[10]

theorem closing_q7_eight_eleven_ten_coupled_residual
    (Q : Nat → List Nat) (B : List Nat) (n c : Nat)
    (hc : c=2 ∨ c=6)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ7Eight : (Q 7).take 8=[8,11,10,7,8,8,1,c]) :
    ClosingOpeningWholeState Q B n ∧ B581CommonCoupledResidual Q c := by
  have hcLower : 2≤c := by omega
  have hThree : ThreeFiveSameWordData Q := hWhole.1.1.1.2.2
  have hCases := (closing_q7_eight_eleven_ten_phase6_cases
    Q B n c hWhole hQ7Eight).2
  unfold B581PhaseSixCommonData at hCases
  rcases hCases with ⟨E,hQ5,hState,hMap,hScan⟩ |
      ⟨E,hQ5,hState,hMap,hScan⟩ | ⟨E,hQ5,hState,hMap,hScan⟩
  · exact False.elim (phase6_three_two_three_branch_impossible
      E ((Q 7).drop 8) c hcLower hState hMap)
  · exact False.elim (closing_phase6_three_two_seven_branch_impossible
      Q B n E (1::c::((Q 7).drop 8++[4])) (by simp)
      hWhole hQ5 hState hMap)
  · have hResidual := phase6_seven_twelve_seven_tail E ((Q 7).drop 8) c hc
      hMap.source_bounded hMap.image_bounded hState hMap.source_reverse hScan
    have hSix := phase6_seven_twelve_seven_six_cases E ((Q 7).drop 8) c hc hResidual
    obtain ⟨X,hE⟩ : ∃ X, E=5::X := by
      rcases hResidual with ⟨K,hWord,_,_,_⟩ | ⟨K,hWord,_,_,_,_⟩
      · exact ⟨3::10::9::K,by
          simpa only [List.cons_append,List.nil_append] using hWord⟩
      · exact ⟨3::15::9::K,by
          simpa only [List.cons_append,List.nil_append] using hWord⟩
    have hQ5Word : Q 5=7::12::7::5::X := by
      simpa only [hE] using hQ5
    have hResidualX : PhaseSixSevenTwelveSevenResidual (5::X) ((Q 7).drop 8) c := by
      simpa only [hE] using hResidual
    have hSixX : PhaseSixSevenTwelveSevenCases (5::X) ((Q 7).drop 8) c := by
      simpa only [hE] using hSix
    obtain ⟨D,hQ3,hDState,hDMap,hDScan⟩ :=
      three_five_seven_twelve_seven_five_complete_cut Q X hThree hQ5Word
    exact ⟨hWhole,⟨X,D,hQ5Word,hResidualX,hSixX,hQ3,hDState,hDMap,hDScan⟩⟩

#print axioms closing_q7_eight_eleven_ten_coupled_residual
end B581CommonCoupledSameWord
end UniformCapLeftTailDynamics

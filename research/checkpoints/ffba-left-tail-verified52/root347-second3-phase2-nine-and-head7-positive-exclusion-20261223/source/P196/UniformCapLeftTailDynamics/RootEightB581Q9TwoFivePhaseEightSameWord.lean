import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFivePhaseEight
import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFiveSameWord

/-! Two/five phase8 data on the SAME complete Q/B/n.
The source prefix describes V=U++[4], while Q7=8::U.
Cut10 remains independent of n. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseSevenNineSameWordPredecessor ClosingOpeningSameWordPredecessor
open PhaseThirteenCommonSixTerminalCut PhaseSixteenEighteenB581ForwardSources
open B581Row107Q11SurvivorNext B581Row107Q11SurvivorSameWord
open B581Q9TwoFiveCut B581Q9TwoFiveSameWord
open B581Q9TwoFivePhaseEight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9TwoFivePhaseEightSameWord

theorem closing_q9_two_five_phase8_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ9Ten : (Q 9).take 10=q9TwoFivePrefix) :
    ClosingOpeningWholeState Q B n ∧
      ∃ U, Q 7=8::U ∧
        PhaseEightTwoFiveCutData (U++[4]) ((Q 9).drop 10) := by
  have hSeven : PhaseSevenNinePredecessorPrefix Q B n := hWhole.1.1.1.1.1
  have hQ8 := hSeven.1.2.1
  rcases hSeven.2 with
    ⟨U,V,a,A,hVword,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6,ha,
      hPrefix6,hResidual6,h6f,h6r,hQ6,hQ7,hV,hRow8,hVf,hVr,
      hMap6,hMapResidual,hMapV,hState7,hStateV,hWhole7,hWholeU,
      hLength7,hLength8,hLength9V,hLength7V,hTakeV,hTake7,hMember,hKeepV,hKeep7⟩
  have hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) := by
    simpa only [hRow8] using hQ8
  let H := (Q 9).drop 10
  have hQ9Split : Q 9=q9TwoFivePrefix++H := by
    dsimp only [H]
    rw [←hQ9Ten,List.take_append_drop]
  have hFixedMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8=
      (q9TwoFivePrefix++H)++[16] :=
    hMapV.trans (congrArg (fun W : List Nat => W++[16]) hQ9Split)
  have hCut : PhaseEightTwoFiveCutData V H :=
    phase8_q9_two_five_complete_cut V H hV hImage hStateV hVr
      (by simpa only [q9TwoFivePrefix,List.append_assoc] using hFixedMap)
  refine ⟨hWhole,U,h7,?_⟩
  simpa only [hVword,H] using hCut

theorem closing_b581_row107_q9_two_five_coupled_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ11Ten : (Q 11).take 10=q11SurvivorSix)
    (hQ9Ten : (Q 9).take 10=q9TwoFivePrefix) :
    ClosingOpeningWholeState Q B n ∧ B581Q9TwoFiveData Q B ∧
      ∃ U, Q 7=8::U ∧
        PhaseEightTwoFiveCutData (U++[4]) ((Q 9).drop 10) := by
  exact ⟨hWhole,
    (closing_b581_row107_q9_two_five_next
      Q B n hWhole hB9 hC10 hQ11Ten hQ9Ten).2,
    (closing_q9_two_five_phase8_data Q B n hWhole hQ9Ten).2⟩

#print axioms closing_q9_two_five_phase8_data
#print axioms closing_b581_row107_q9_two_five_coupled_data
end B581Q9TwoFivePhaseEightSameWord
end UniformCapLeftTailDynamics

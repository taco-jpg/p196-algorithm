import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFiveSmallHeadStep
import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFiveSameWord

/-! Join the next phase10 cell to the retained SAME-parent two/five data.
The phase12 correlations, all original records, and fixed-cut independence
from n remain explicit. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open PhaseSixteenEighteenB581ForwardSources PhaseThirteenCommonSixTerminalCut
open B581Row107Q11SurvivorNext B581Q9TwoFiveCut
open B581Q9TwoFiveSameWord B581Q9TwoFiveSmallHeadStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9TwoFiveSmallHeadSameWord

theorem closing_b581_row107_q9_two_five_three_steps
    (Q : Nat → List Nat) (B U : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ11Ten : (Q 11).take 10=q11SurvivorSix)
    (hQ9Ten : (Q 9).take 10=q9TwoFivePrefix)
    (hTailThree : (Q 11).drop 10=3::U) :
    ClosingOpeningWholeState Q B n ∧ B581Q9TwoFiveData Q B ∧
      ∃ V x D, (Q 9).drop 10=10::V ∧ U=x::D ∧
        TwoFiveThreeSurvivingHeadCase
          x (exitCarry D.reverse 1) (((Q 13).drop 10).tail.headD 0) ∧
        PhaseTenTwoFiveSmallHeadStep V D x := by
  obtain ⟨hKeep,hData,x,D,hU,hCase⟩ :=
    closing_b581_row107_q9_two_five_three_head_cases
      Q B U n hWhole hB9 hC10 hQ11Ten hQ9Ten hTailThree
  have hSmall : x=4 ∨ x=8 ∨ x=9 := by
    rcases hCase with hFour | hEight | hNine
    · exact Or.inl hFour.1
    · exact Or.inr (Or.inl hEight.1)
    · exact Or.inr (Or.inr hNine.1)
  rcases hData.next_steps with hThree | hSeven
  · obtain ⟨V,T,hSource,hTarget,hV,hVImage,hVReverse,hVState,hVMap,
      hTargetState,hPhase12⟩ := hThree
    have hUT : U=T := (List.cons.inj (hTailThree.symm.trans hTarget)).2
    have hTWord : T=x::D := hUT.symm.trans hU
    have hMap :
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
          (1+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=
          (x::D)++[10] :=
      hVMap.trans (congrArg (fun W : List Nat => W++[10]) hTWord)
    have hAligned : AlignedPaddedState V ((x::D)++[10]) 1 1 1 1 4 1 :=
      { source_bounded := hV
        image_bounded := hVImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hVReverse
        source_reverse_bit := by decide
        scan := ⟨0,
          1+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1,
          by decide,by omega,hMap⟩ }
    exact ⟨hKeep,hData,V,x,D,hSource,hU,hCase,
      phase10_state_six_small_head_step V D x hSmall hVState hAligned⟩
  · obtain ⟨V,T,hSource,hTarget,hV,hVImage,hVReverse,hVState,hVMap,
      hTargetState,hPhase12⟩ := hSeven
    have hBad : (3:Nat)=7 :=
      (List.cons.inj (hTailThree.symm.trans hTarget)).1
    omega

#print axioms closing_b581_row107_q9_two_five_three_steps
end B581Q9TwoFiveSmallHeadSameWord
end UniformCapLeftTailDynamics

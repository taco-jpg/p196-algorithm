import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseFortyThreePhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveExclusion

/-! Reuse the accepted second7 continuation on the SAME original D7 orbit.
The three actual head guards come from the retained original Q37, Q39,
and Q43 words. The complete accepted continuation, lower trace, no2 result,
and phase49 head7 result remain together. No new caller guard is added.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenPhaseFortyThreePhysical
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenFiveExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenAcceptedContinuationPhysical

structure U9SevenAcceptedContinuationOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseFortyThreeOriginalData Q B
  source_heads :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 37).tail.headD 0=6 ∧ (Q 39).tail.headD 0=6 ∧
        (Q 43).tail.headD 0=7
  continuation :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
        (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7

theorem closing_b581_row107_u9_seven_accepted_continuation_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenAcceptedContinuationOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase43_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hHeads :
      ∀ X : List Nat,
        Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        (Q 37).tail.headD 0=6 ∧ (Q 39).tail.headD 0=6 ∧
          (Q 43).tail.headD 0=7 := by
    intro X hThree
    have hWord37 :=
      (hOld.2.2.earlier.earlier.earlier.earlier.earlier.late X hThree).1
    have hSecond37 : (Q 37).tail.headD 0=6 :=
      congrArg (fun A : List Nat => A.tail.headD 0) hWord37
    obtain ⟨hSigma,hTau,hRho,hZeta,hWord39,hRest39⟩ :=
      hOld.2.2.earlier.earlier.late X hThree
    have hSecond39 : (Q 39).tail.headD 0=6 :=
      congrArg (fun A : List Nat => A.tail.headD 0) hWord39
    have hWord43 := (hOld.2.2.late X hThree).2.2.1
    have hSecond43 : (Q 43).tail.headD 0=7 :=
      congrArg (fun A : List Nat => A.tail.headD 0) hWord43
    exact ⟨hSecond37,hSecond39,hSecond43⟩
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      source_heads := hHeads
      continuation := ?_ }⟩
  intro X hThree
  have hActualHeads := hHeads X hThree
  exact returning_phase43_seven_phase49_seven Q h hActualHeads.1
    (Or.inr hActualHeads.2.1) hActualHeads.2.2

#print axioms closing_b581_row107_u9_seven_accepted_continuation_physical
end B581Row107U9SevenAcceptedContinuationPhysical
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenAcceptedOpeningPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenFiveLateHead
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenSixtyRefined
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineSevenNineExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixRefined
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources

/-! Select the actual phase49 second8 on the SAME original D7 orbit.
The original phase45 third5 gives the new6--9 interval. Existing accepted
phase50 rows, no-nine result and six-refined result then select8.
The full accepted producer results and original opening record remain.
The pending general four-exclusion and its missing source are not imports.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenAcceptedOpeningPhysical B581U9SevenFiveLateHead
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenOpeningRows
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenSevenNineSixty PhaseFortyNineSevenNineExclusion
open PhaseFortyThreeSevenSixRefined PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenAcceptedEightPhysical

abbrev U9SevenAcceptedLateSuppliers (Q : Nat → List Nat) : Prop :=
  ((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧ SevenSevenSixtyRefined Q) ∧
  ((((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      PhaseFortyThreeSevenPhaseFortyTwoLower.SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      PhaseFortyThreeSevenSevenEarlier.SevenSevenEarlierTrace Q) ∧
      PhaseFortyThreeSevenSevenSameJ.SevenSevenSameJTrace Q) ∧
      NineSixtyContinuation Q) ∧
    (Q 49).tail.headD 0≠9 ∧ (Q 45).tail.tail.headD 0≠8 ∧
    ((Q 45).tail.tail.headD 0=5 ∨ (Q 45).tail.tail.headD 0=7))

structure U9SevenAcceptedEightOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenAcceptedOpeningOriginalData Q B
  suppliers :
    ∀ X : List Nat, Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      U9SevenAcceptedLateSuppliers Q
  interval :
    ∀ X : List Nat, Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      6≤(Q 49).tail.headD 0 ∧ (Q 49).tail.headD 0≤9
  late :
    ∀ X : List Nat, Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (Q 49).tail.headD 0=8 ∧
        exitCarry (Q 49).tail.tail.reverse 0=1 ∧
        (Q 45).tail.tail.headD 0=5 ∧
        SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧
        SevenEightOpeningFacts Q

theorem closing_b581_row107_u9_seven_accepted_eight_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenAcceptedEightOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_accepted_opening_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hSuppliers :
      ∀ X : List Nat, Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        U9SevenAcceptedLateSuppliers Q := by
    intro X hThree
    have hHeads := hOld.2.2.earlier.source_heads X hThree
    exact ⟨returning_phase43_seven_seven_sixty_refined
      Q h hHeads.1 (Or.inr hHeads.2.1) hHeads.2.2,
      returning_phase43_seven_seven_nine_exclusion
      Q h hHeads.1 (Or.inr hHeads.2.1) hHeads.2.2⟩
  have hBoth :
      ∀ X : List Nat, Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      (6≤(Q 49).tail.headD 0 ∧ (Q 49).tail.headD 0≤9) ∧
      (Q 49).tail.headD 0=8 ∧
        exitCarry (Q 49).tail.tail.reverse 0=1 ∧
        (Q 45).tail.tail.headD 0=5 ∧
        SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧
        SevenEightOpeningFacts Q := by
    intro X hThree
    have hEarlier := (hOld.2.2.opening X hThree).1
    have hFive : (Q 45).tail.tail.headD 0=5 :=
      (hOld.2.2.late X hThree).2.2.2.2
    have hBounds := (seven_five_actual_late_head_bounds Q hEarlier hFive).2.2
    have hSup := hSuppliers X hThree
    have hNo9 : (Q 49).tail.headD 0≠9 := hSup.2.2.1
    have hSixty : ThreeSixtySourceTrace Q := hSup.1.2.2.2
    obtain ⟨z,s,t,q,a,d,R,X50,J,Y52,S,T,V,B55,
      h49late,h50,h51,h52,h53,hSword,h54,h55,h56,
      hR,hX50,hJ,hY52,hS,hT,hTne,hV,hB55,hB55ne,ht,hq,
      hSr,hTf,hB55f,hVword,ha,hd,hMap54,hBlen,
      hMap50,hMap52,hRows60,hRows52,hRows50⟩ := hSixty
    have hzActual : (Q 49).tail.headD 0=z :=
      congrArg (fun A : List Nat => A.tail.headD 0) h49late
    have hSixEight : (Q 49).tail.headD 0=6 ∨ (Q 49).tail.headD 0=8 := by
      rcases hRows50 with h4 | h60 | h61 | h8 | h9
      · have hFour : (Q 49).tail.headD 0=4 := hzActual.trans h4.1
        omega
      · exact Or.inl (hzActual.trans h60.1)
      · exact Or.inl (hzActual.trans h61.1)
      · exact Or.inr (hzActual.trans h8.1)
      · exact False.elim (hNo9 (hzActual.trans h9.1))
    have hEight : (Q 49).tail.headD 0=8 := by
      rcases hSixEight with h6 | h8
      · have hSeven : (Q 45).tail.tail.headD 0=7 :=
          (seven_six_refined_sources Q hEarlier h6).2.1
        exact False.elim ((by decide : (5 : Nat)≠7) (hFive.symm.trans hSeven))
      · exact h8
    have hHeads := hOld.2.2.earlier.source_heads X hThree
    have hEightKeep := returning_phase43_seven_eight_opening_five
      Q h hHeads.1 (Or.inr hHeads.2.1) hHeads.2.2 hEight
    have hEightFacts : SevenEightOpeningFacts Q := hEightKeep.2.2.2
    have hPort : exitCarry (Q 49).tail.tail.reverse 0=1 :=
      hEightFacts.2.2.2.2.2.2.2.2.2.2
    exact ⟨hBounds,hEight,hPort,hFive,hEightKeep.2⟩
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      suppliers := hSuppliers
      interval := ?_
      late := ?_ }⟩
  · intro X hThree
    exact (hBoth X hThree).1
  · intro X hThree
    exact (hBoth X hThree).2

#print axioms closing_b581_row107_u9_seven_accepted_eight_physical
end B581Row107U9SevenAcceptedEightPhysical
end UniformCapLeftTailDynamics

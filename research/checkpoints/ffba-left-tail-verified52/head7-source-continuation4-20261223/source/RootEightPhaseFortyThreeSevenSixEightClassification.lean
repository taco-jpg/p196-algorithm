import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenFourExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixReverseZero
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineSevenNineUniversal

/-! Join the existing exclusions and correlated opening theorems on the
same actual Q. This is an exhaustive necessary two-branch classification,
not a realizability assertion or a contradiction for either survivor. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFiftyHeadExclusion
open PhaseFiftyOneFiftyThreeComplete PhaseFortyNineFiftyTwoHeadRows
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenOpeningRows
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenSevenFourExclusion
open PhaseFortyThreeSevenEvenOpening PhaseFortyThreeSevenSixRefined
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyNineSevenNineUniversal PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenSixEightClassification

/-- Each survivor retains its complete existing producer record. -/
abbrev SevenSixEightAlternatives (Q : Nat → List Nat) : Prop :=
  ((Q 49).tail.headD 0=6 ∧ SevenSixZeroFollowingTrace Q) ∨
  ((Q 49).tail.headD 0=8 ∧ SevenSevenOpeningFacts Q ∧
    SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q)

/-- These are the actual phase49 second cell, following reverse outlet,
and phase45 third cell, with no independent scalar witnesses. -/
abbrev SevenSixEightCarryRows (Q : Nat → List Nat) : Prop :=
  ((Q 49).tail.headD 0=6 ∧
    exitCarry (Q 49).tail.tail.reverse 0=0 ∧
    (Q 45).tail.tail.headD 0=7) ∨
  ((Q 49).tail.headD 0=8 ∧
    exitCarry (Q 49).tail.tail.reverse 0=1 ∧
    (Q 45).tail.tail.headD 0=5)

/-- The exact complete result of the existing universal exclusion. -/
abbrev UniversalSevenNoNineTrace (Q : Nat → List Nat) : Prop :=
  (Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
    FiftyOneFiftyThreeTrace Q ∧ FortyNineFiftyTwoTrace Q) ∧
  (Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
    FiftyOneFiftyThreeTrace Q ∧ FiftyFourFiftyFiveTrace Q ∧
    FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q) ∧
  ((Q 49).headD 0=7 → (Q 49).tail.headD 0≠9)

/-- Only existing theorem applications and projections are used.
The full late row belongs to the literal Q49 word before its second
entry is identified; excluded alternatives never become fresh tails. -/
theorem seven_six_eight_classification
    (Q : Nat → List Nat) (hEarlier : SevenSevenEarlierTrace Q)
    (hSame : SevenSevenSameJTrace Q) (hSixty : ThreeSixtySourceTrace Q)
    (hNoNine : (Q 49).tail.headD 0≠9) :
    (SevenSevenEarlierTrace Q ∧ SevenSevenSameJTrace Q ∧
      ThreeSixtySourceTrace Q ∧ (Q 49).tail.headD 0≠9) ∧
      SevenSixEightAlternatives Q := by
  have hEarlierKeep := hEarlier
  have hSameKeep := hSame
  have hSixtyKeep := hSixty
  have hNoFour : (Q 49).tail.headD 0≠4 := by
    intro h4
    exact seven_seven_second_four_impossible Q hEarlier hSixty h4
  obtain ⟨z,s,t,q,a,d,R,X,J,Y,S,T,V,B,
    h49,_h50,_h51,_h52,_h53,_hST,_h54,_h55,_h56,
    _hR,_hX,_hJ,_hY,_hS,_hT,_hTne,_hV,_hB,_hBne,
    _ht,_hq,_hSr,_hTf,_hBf,_hVword,_ha,_hd,_hMap54,_hBlen,
    _hMap50,_hMap52,_hRows60,_hRows52,hRows50⟩ := hSixty
  have hActual : (Q 49).tail.headD 0=z := by
    simp only [h49,List.tail_cons,List.headD_cons]
  have hSixEight : (Q 49).tail.headD 0=6 ∨ (Q 49).tail.headD 0=8 := by
    rcases hRows50 with h4 | h60 | h61 | h8 | h9
    · exact False.elim (hNoFour (hActual.trans h4.1))
    · exact Or.inl (hActual.trans h60.1)
    · exact Or.inl (hActual.trans h61.1)
    · exact Or.inr (hActual.trans h8.1)
    · exact False.elim (hNoNine (hActual.trans h9.1))
  refine ⟨⟨hEarlierKeep,hSameKeep,hSixtyKeep,hNoNine⟩,?_⟩
  rcases hSixEight with h6 | h8
  · have hSix := seven_six_following_reverse_zero Q
      hEarlierKeep hSameKeep hSixtyKeep h6
    exact Or.inl ⟨h6,hSix.2.2⟩
  · have hEight := seven_eight_opening_five Q hEarlierKeep hSameKeep h8
    exact Or.inr ⟨h8,hEight.2.2⟩

/-- The complete classification implies the two literal carry rows. -/
theorem seven_six_eight_carry_row
    (Q : Nat → List Nat) (h : SevenSixEightAlternatives Q) :
    SevenSixEightCarryRows Q := by
  rcases h with ⟨h6,hSix⟩ | ⟨h8,_hOpening,_hEven,hEight⟩
  · exact Or.inl ⟨h6,hSix.2,hSix.1.2.1⟩
  · obtain ⟨hw,_hL,_hM,_hMr,_hPr,_hn46,_hn47,_hKr,_hy,_hYr,hRr⟩ := hEight
    exact Or.inr ⟨h8,hRr,hw⟩

/-- Preserve both full physical producers, including the universal
phase49--60 traces, then append the exhaustive correlated alternatives. -/
theorem returning_phase43_seven_six_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    ((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      UniversalSevenNoNineTrace Q ∧ SevenSixEightAlternatives Q ∧
      SevenSixEightCarryRows Q := by
  have hKeep := returning_phase43_seven_seven_sixty_refined Q h hsix hp hk7
  have hUniversal := returning_phase49_seven_nine_exclusion Q h
  have hNoNine := hUniversal.2.2 hKeep.1.1.1.1.2
  have hClass := seven_six_eight_classification Q
    hKeep.1.1.1.2 hKeep.1.1.2 hKeep.2.2.2 hNoNine
  exact ⟨hKeep,hUniversal,hClass.2,seven_six_eight_carry_row Q hClass.2⟩

/-- The original phase12 witness and phase33 second9 premise are retained
without alteration in the complete first producer. -/
theorem returning_phase12_two_second9_seven_six_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) (hk7 : (Q 43).tail.headD 0=7) :
    ((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      UniversalSevenNoNineTrace Q ∧ SevenSixEightAlternatives Q ∧
      SevenSixEightCarryRows Q := by
  have hKeep := returning_phase12_two_second9_seven_seven_sixty_refined
    Q h P hrow12 h9 hk7
  have hUniversal := returning_phase49_seven_nine_exclusion Q h
  have hNoNine := hUniversal.2.2 hKeep.1.1.1.1.2
  have hClass := seven_six_eight_classification Q
    hKeep.1.1.1.2 hKeep.1.1.2 hKeep.2.2.2 hNoNine
  exact ⟨hKeep,hUniversal,hClass.2,seven_six_eight_carry_row Q hClass.2⟩

#print axioms seven_six_eight_classification
#print axioms seven_six_eight_carry_row
#print axioms returning_phase43_seven_six_eight
#print axioms returning_phase12_two_second9_seven_six_eight
end PhaseFortyThreeSevenSixEightClassification
end UniformCapLeftTailDynamics

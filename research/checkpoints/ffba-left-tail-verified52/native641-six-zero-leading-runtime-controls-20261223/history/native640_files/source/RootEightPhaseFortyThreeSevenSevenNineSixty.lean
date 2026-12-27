import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenSameJ
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenOpeningRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSixty

/-! Generic head9 reuse for the surviving K7 head7 arm. No K2 physical
hypothesis is needed by the existing raw phase49--60 source theorems. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenOpeningRows
open PhaseFortyThreeTwoSameJ PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenSevenNineSixty

abbrev NineSixtyWords (Q : Nat → List Nat) : Prop :=
  TwoSameJWords Q ∧ TwoFiftyFiveWords Q ∧ TwoSixtyWords Q

/-- The true following suffix R has reverse0 exit0 because the same
9::R has reverse0 exit0. Existing complete raw producers then apply. -/
theorem seven_seven_nine_sixty_sources
    (Q : Nat → List Nat) (hCont : SevenContinuationTrace Q)
    (hSame : SevenSevenSameJTrace Q)
    (h54 : FiftyFourFiftyFiveTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (h9 : (Q 49).tail.headD 0=9) : NineSixtyWords Q := by
  obtain ⟨hHead12,hSix,hRows,h50prior,h47,h5153,h4952,hActual⟩ := hCont
  obtain ⟨z,R,X,J,Y,S,h49,h50,h51,h52,h53,
    hR,hRne,hX,hJ,hJne,hY,hYne,hS,hSne,hz4,hJf,hJr,hSr,hzr,
    hXword,hYword,hfull50,hfull52,hmap50,hmap52,hrows52,hrows50,hS9⟩ := hSame
  have hz9 : z=9 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using h9
  have hquot : (9+exitCarry R.reverse 0)/10=0 := by
    simpa only [hz9,List.reverse_cons,exit_append,exitCarry] using hzr
  have hRr : exitCarry R.reverse 0=0 := by omega
  have h49head : (Q 49).headD 0=7 := by simp only [h49,List.headD_cons]
  have h50head : (Q 50).headD 0=15 := by simp only [h50,List.headD_cons]
  have h51head : (Q 51).headD 0=7 := by simp only [h51,List.headD_cons]
  have h51next : exitCarry (Q 51).tail.reverse 1=1 := by
    simpa only [h51,List.tail_cons] using hJr
  have h49following : exitCarry (Q 49).tail.tail.reverse 0=0 := by
    simpa only [h49,List.tail_cons] using hRr
  have hlate := phase49_nine_same_j_complete Q h4952.1 h5153
    h49head h50head h51head h51next h9 h49following
  have h55 := two_same_j_fiftyfive_sources Q hlate h54
  have h60 := two_fiftyfive_sixty_sources Q h55.2 hHeads
  exact ⟨hlate,h55.2,h60.2⟩

/-- The already-derived actual W-head8 implication supplies the same
Q49 second9; no extra following-carry premise is introduced. -/
theorem seven_seven_eight_sixty_sources
    (Q : Nat → List Nat) (hCont : SevenContinuationTrace Q)
    (hSame : SevenSevenSameJTrace Q)
    (hOpening : SevenSevenOpeningFacts Q)
    (h54 : FiftyFourFiftyFiveTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (h8 : (Q 45).tail.tail.headD 0=8) : NineSixtyWords Q := by
  have h9 : (Q 49).tail.headD 0=9 :=
    (hOpening.2.2.2.2 h8).2.2.2.2
  exact seven_seven_nine_sixty_sources Q hCont hSame h54 hHeads h9

abbrev NineSixtyContinuation (Q : Nat → List Nat) : Prop :=
  (PhaseThirtyThreeTwelveCoupledTrace.Head12CompleteTrace Q ∧
    PhaseFiftyHeadExclusion.FiftyHeadTrace Q ∧
    PhaseFiftyOneFiftyThreeComplete.FiftyOneFiftyThreeTrace Q ∧
    FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
    FiftySixSixtyHeadRows Q) ∧
  SevenSevenOpeningFacts Q ∧
  ((Q 49).tail.headD 0=9 → NineSixtyWords Q) ∧
  ((Q 45).tail.tail.headD 0=8 → NineSixtyWords Q)

/-- Preserve the entire universal late producer alongside both
conditional joins. Neither antecedent is assumed to occur. -/
theorem seven_seven_nine_sixty_complete
    (Q : Nat → List Nat) (hCont : SevenContinuationTrace Q)
    (hSame : SevenSevenSameJTrace Q) (hOpening : SevenSevenOpeningFacts Q)
    (hLate : PhaseThirtyThreeTwelveCoupledTrace.Head12CompleteTrace Q ∧
      PhaseFiftyHeadExclusion.FiftyHeadTrace Q ∧
      PhaseFiftyOneFiftyThreeComplete.FiftyOneFiftyThreeTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q) : NineSixtyContinuation Q := by
  exact ⟨hLate,hOpening,
    seven_seven_nine_sixty_sources Q hCont hSame hLate.2.2.2.1 hLate.2.2.2.2.2,
    seven_seven_eight_sixty_sources Q hCont hSame hOpening
      hLate.2.2.2.1 hLate.2.2.2.2.2⟩

theorem returning_phase43_seven_seven_nine_sixty
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    ((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      NineSixtyContinuation Q := by
  have hkeep := returning_phase43_seven_seven_same_j Q h hsix hp hk7
  have hOpening := (seven_seven_earlier_opening Q hkeep.1.2).2
  have hLate := returning_phase56_sixty_head_rows Q h
  exact ⟨hkeep,seven_seven_nine_sixty_complete Q hkeep.1.1.1.1
    hkeep.2 hOpening hLate⟩

theorem returning_phase12_two_second9_seven_seven_nine_sixty
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) (hk7 : (Q 43).tail.headD 0=7) :
    ((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧ NineSixtyContinuation Q := by
  have hkeep := returning_phase12_two_second9_seven_seven_same_j Q h P hrow12 h9 hk7
  have hOpening := (seven_seven_earlier_opening Q hkeep.1.2).2
  have hLate := returning_phase56_sixty_head_rows Q h
  exact ⟨hkeep,seven_seven_nine_sixty_complete Q hkeep.1.1.1.2.1
    hkeep.2 hOpening hLate⟩

end PhaseFortyThreeSevenSevenNineSixty
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenNineSixty.seven_seven_nine_sixty_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenNineSixty.seven_seven_eight_sixty_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenNineSixty.seven_seven_nine_sixty_complete
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenNineSixty.returning_phase43_seven_seven_nine_sixty
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenNineSixty.returning_phase12_two_second9_seven_seven_nine_sixty

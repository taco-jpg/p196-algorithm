import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoHighThreeThirteenObstruction
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixEarlierResidualHeads

/-! The SAME actual residual words satisfy the stricter six correlated
head rows. The complete previous Returning trace remains the first
conjunct. This is a necessary restriction, not a whole high-c3 exclusion.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapAccounting
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierPhaseTwentyNine
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierResidualHeads
open PhaseThirtyThirtyTwoHighThreeThirteenObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierResidualStrict

abbrev SevenSixEarlierHighThreeResidualStrictTrace
    (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenSixEarlierHighThreeResidualTrace Q W ∧
    ((Q 31).drop 7).headD 0≠13 ∧
    HighThreeResidualStrictHeads
      ((Q 29).drop 8) ((Q 31).drop 7) ((Q 33).drop 7) ((Q 35).drop 7)

theorem phase39_seven_six_high_three_residual_strict_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenSixEarlierHighThreeResidualTrace Q W) :
    SevenSixEarlierHighThreeResidualStrictTrace Q W := by
  have hWholeSaved := hKeep
  obtain ⟨hPrevious,hLength,B,S,L,P,V,F,E,
    hPreimage,h33,h35,h29,h30,h31,hS,hL,hP,hV,hB,hF,hE,
    hSr,hSf,hPr,hPf,hVr,hBr,hEchoices,
    hLword,hPword,hVword,hBword,hFword,hEword,hActual⟩ := hKeep
  obtain ⟨hActualSaved,hNot13,hStrict⟩ :=
    high_three_residual_strict_heads S L P V B F E hVword hActual
  refine ⟨hWholeSaved,?_,?_⟩
  · simpa only [h31,List.drop_succ_cons,List.drop_zero] using hNot13
  · simpa only [h29,h31,h33,h35,List.drop_succ_cons,List.drop_zero] using hStrict

theorem returning_phase39_seven_six_actual_high_three_residual_strict_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W)
    (hc3 : (Q 35).tail.tail.tail.tail.tail.tail.headD 0=3) :
    SevenSixEarlierHighThreeResidualStrictTrace Q W := by
  exact phase39_seven_six_high_three_residual_strict_sources Q W
    (returning_phase39_seven_six_actual_high_three_residual_sources Q h W hKeep hc3)

theorem returning_phase39_seven_six_high_three_residual_strict_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::6::W)
    (hc3 : (Q 35).tail.tail.tail.tail.tail.tail.headD 0=3) :
    SevenSixEarlierHighThreeResidualStrictTrace Q W := by
  exact phase39_seven_six_high_three_residual_strict_sources Q W
    (returning_phase39_seven_six_high_three_residual_sources Q h W hPrefix hc3)

#print axioms phase39_seven_six_high_three_residual_strict_sources
#print axioms returning_phase39_seven_six_actual_high_three_residual_strict_sources
#print axioms returning_phase39_seven_six_high_three_residual_strict_sources

end PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierResidualStrict
end UniformCapLeftTailDynamics

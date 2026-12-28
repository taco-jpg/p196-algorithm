import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeLength
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixEarlierResidualStrict

/-! The complete actual high-c3 trace now has at least11 Q29 cells.
Both original Returning interfaces remain first conjuncts. No whole branch
exclusion or native claim is made. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapAccounting
open PhaseTwentyEightThirtyHighThreeLength
open PhaseThirtyThirtyTwoHighThreeThirteenObstruction
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierResidualHeads
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierResidualStrict
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierLength

theorem phase39_seven_six_high_three_length_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenSixEarlierHighThreeResidualStrictTrace Q W) :
    SevenSixEarlierHighThreeResidualStrictTrace Q W ∧
      11≤(Q 29).length := by
  have hWholeSaved := hKeep
  have hStrictSaved := hKeep.2.2
  obtain ⟨hPrevious,hLength,B,S,L,P,V,F,E,
    hPreimage,h33,h35,h29,h30,h31,hS,hL,hP,hV,hB,hF,hE,
    hSr,hSf,hPr,hPf,hVr,hBr,hEchoices,
    hLword,hPword,hVword,hBword,hFword,hEword,hActual⟩ := hKeep.1
  have hStrict : HighThreeResidualStrictHeads S P B E := by
    simpa only [h29,h31,h33,h35,List.drop_succ_cons,List.drop_zero] using hStrictSaved
  have hSourceLength := high_three_complete_source_length S L P V B F E
    hSf hVr hLword hPword hVword hBword hFword hEword hActual hStrict
  refine ⟨hWholeSaved,?_⟩
  have hAdd := Nat.add_le_add_right hSourceLength 8
  simpa only [h29,List.length_cons,Nat.add_assoc,Nat.reduceAdd] using hAdd

theorem returning_phase39_seven_six_actual_high_three_length_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W)
    (hc3 : (Q 35).tail.tail.tail.tail.tail.tail.headD 0=3) :
    SevenSixEarlierHighThreeResidualStrictTrace Q W ∧
      11≤(Q 29).length := by
  exact phase39_seven_six_high_three_length_sources Q W
    (returning_phase39_seven_six_actual_high_three_residual_strict_sources Q h W hKeep hc3)

theorem returning_phase39_seven_six_high_three_length_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::6::W)
    (hc3 : (Q 35).tail.tail.tail.tail.tail.tail.headD 0=3) :
    SevenSixEarlierHighThreeResidualStrictTrace Q W ∧
      11≤(Q 29).length := by
  exact phase39_seven_six_high_three_length_sources Q W
    (returning_phase39_seven_six_high_three_residual_strict_sources Q h W hPrefix hc3)

#print axioms phase39_seven_six_high_three_length_sources
#print axioms returning_phase39_seven_six_actual_high_three_length_sources
#print axioms returning_phase39_seven_six_high_three_length_sources
end PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierLength
end UniformCapLeftTailDynamics

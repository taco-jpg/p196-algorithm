import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoEightSixTwo
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixSevenSevenEarlierSameWord

/-! Attach the four retained phase1 source prefixes to the SAME raw26
seven-seven parent. The complete phase2 remainder is the physical
Q3.drop7++[16], while its source keeps the literal trailing10 state.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdCorrelatedPairs
open B537RawTwentySixSevenSevenEarlierSameWord B537PhaseTwoEightSixTwo
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixSevenSevenPhaseOneSameWord

theorem closing_q11_raw_twenty_six_seven_seven_phase1_same_word
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7]) :
    ClosingOpeningWholeState Q B n ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdNineResidual Q ∧
      MarkedTwelveNineResidual ((Q 9).drop 8) ((Q 11).drop 10++[10]) ∧
      ThirdTenthPairData Q ∧ SevenSevenEarlierData Q ∧
      PhaseTwoEightSixTwoCases (Q 1) ((Q 3).drop 7++[16]) := by
  have hEarlier := closing_q11_raw_twenty_six_seven_seven_earlier_same_word
    Q B n hWhole hPrefix hThird hSeven
  have hNew : PhaseTwoEightSixTwoCases (Q 1) ((Q 3).drop 7++[16]) := by
    obtain ⟨X,U,hQ3Word,hCases⟩ := hEarlier.2.2.2.2.2.2
    have hAttach (d e : Nat) (hPair : (d=4 ∧ e=5) ∨ (d=8 ∧ e=10))
        (hXWord : X=8::6::2::d::e::U) :
        PhaseTwoEightSixTwoCases (Q 1) ((Q 3).drop 7++[16]) := by
      have hDrop4 : (Q 3).drop 4=8::6::2::d::e::U := by
        rw [hQ3Word,hXWord]
        rfl
      have hOld : PhaseTwoFourCases (Q 1) (8::6::2::d::e::(U++[16])) := by
        simpa only [hDrop4,List.cons_append] using hEarlier.2.2.1
      have hRest : U++[16]≠[] := by
        intro he
        have hl := congrArg List.length he
        simp only [List.length_append,List.length_cons,List.length_nil] at hl
        omega
      have hRaw := phase2_four_cases_eight_six_two
        (Q 1) (U++[16]) d e hPair hRest hOld
      have hDrop7 : (Q 3).drop 7=d::e::U := by
        rw [hQ3Word,hXWord]
        rfl
      simpa only [hDrop7,List.cons_append] using hRaw
    rcases hCases with ⟨hXWord,hZeroCases⟩ | ⟨hXWord,hPositiveCases⟩
    · exact hAttach 4 5 (Or.inl ⟨rfl,rfl⟩) hXWord
    · exact hAttach 8 10 (Or.inr ⟨rfl,rfl⟩) hXWord
  exact ⟨hWhole,hEarlier.2.1,hEarlier.2.2.1,hEarlier.2.2.2.1,
    hEarlier.2.2.2.2.1,hEarlier.2.2.2.2.2.1,hEarlier.2.2.2.2.2.2,hNew⟩

#print axioms closing_q11_raw_twenty_six_seven_seven_phase1_same_word
end B537RawTwentySixSevenSevenPhaseOneSameWord
end UniformCapLeftTailDynamics

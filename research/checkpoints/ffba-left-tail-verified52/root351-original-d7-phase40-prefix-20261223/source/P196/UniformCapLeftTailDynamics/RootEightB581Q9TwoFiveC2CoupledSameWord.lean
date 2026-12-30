import P196.UniformCapLeftTailDynamics.RootEightB581CommonC2FirstElevenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581C6CoupledQ9SameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFivePhaseEightSameWord
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNonfourPrefix

/-! Refine both original c2 phase8 alternatives at the physical Q7 cut11.
The last selected coefficient2/6 is not the appended4, so the nonfour-prefix
guard supplies the complete actual prefix without a new length premise.
The original phase8 record and c6 continuation remain unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThreeFiveSameWordPredecessor ClosingOpeningSameWordPredecessor
open B581CommonCoupledSameWord B581CommonPhaseTwoZeroSameWord
open B581CommonPhaseTwoSourceTwoSameWord B581CommonC2FirstElevenSameWord
open B581CommonC6FirstTenSameWord B581C6CoupledQ9SameWord
open B581Q9TwoFiveCut B581Q9TwoFivePhaseEight B581Q9TwoFivePhaseEightSameWord
open PhaseSevenNonfourPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9TwoFiveC2CoupledSameWord

theorem closing_q9_two_five_c2_coupled_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ9Ten : (Q 9).take 10=q9TwoFivePrefix) :
    ClosingOpeningWholeState Q B n ∧
      (∃ U, Q 7=8::U ∧ PhaseEightTwoFiveCutData (U++[4]) ((Q 9).drop 10)) ∧
      ((∃ d, (d=2 ∨ d=6) ∧
        (Q 7).take 11=[8,11,10,7,8,8,1,2,5,5,d] ∧
        B581CommonCoupledResidual Q 2 ∧
        B581CommonPhaseTwoZeroResidual Q 2 ∧
        B581CommonPhaseTwoSourceTwoResidual Q 2 ∧
        C2PhaseFourSixResidual Q ((Q 7).drop 11) d) ∨
       ((Q 7).take 9=[8,11,10,7,8,8,1,6,10] ∧
        C6PhaseFourSixResidual Q ((Q 7).drop 9) ∧
        C6TwelveActualData Q ((Q 7).drop 9))) := by
  have hOld := closing_q9_two_five_phase8_data Q B n hWhole hQ9Ten
  obtain ⟨U,hQ7,hCut⟩ := hOld.2
  have hTwo (W : List Nat) (d : Nat) (hd : d=2 ∨ d=6)
      (hWord : U++[4]=[11,10,7,8,8,1,2,5,5,d]++W) :
      ∃ a, (a=2 ∨ a=6) ∧
        (Q 7).take 11=[8,11,10,7,8,8,1,2,5,5,a] ∧
        B581CommonCoupledResidual Q 2 ∧
        B581CommonPhaseTwoZeroResidual Q 2 ∧
        B581CommonPhaseTwoSourceTwoResidual Q 2 ∧
        C2PhaseFourSixResidual Q ((Q 7).drop 11) a := by
    have hdNotFour : d≠4 := by omega
    have hWordForTake :
        U++[4]=[11,10,7,8,8,1,2,5,5]++d::W := by
      simpa only [List.cons_append,List.nil_append] using hWord
    have hTake := phase7_prefix_nonfour
      U (U++[4]) [11,10,7,8,8,1,2,5,5] W d rfl hWordForTake hdNotFour
    have hQ7Eleven : (Q 7).take 11=[8,11,10,7,8,8,1,2,5,5,d] := by
      simpa only [hQ7,List.length_cons,List.length_nil,Nat.reduceAdd,
        List.cons_append,List.nil_append] using hTake
    have hNew := closing_q7_c2_first_eleven_cases Q B n d hd hWhole hQ7Eleven
    exact ⟨d,hd,hQ7Eleven,hNew.2⟩
  refine ⟨hWhole,hOld.2,?_⟩
  rcases hCut with ⟨W,hWord,_,_,_⟩ | ⟨W,hWord,_,_,_⟩ | ⟨W,hWord,_,_,_⟩
  · exact Or.inl (hTwo W 2 (Or.inl rfl) hWord)
  · exact Or.inl (hTwo W 6 (Or.inr rfl) hWord)
  · have hLength : 8+1≤(U++[4]).length := by
      rw [hWord]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have hTake := phase7_take_from_terminal_four U (U++[4]) 8 rfl hLength
    have hQ7Nine : (Q 7).take 9=[8,11,10,7,8,8,1,6,10] := by
      simpa only [hQ7,hWord,List.cons_append,List.nil_append,
        List.take_succ_cons,List.take_zero] using hTake
    have hNew := closing_q7_c6_first_ten_data Q B n hWhole hQ7Nine
    exact Or.inr ⟨hQ7Nine,hNew.2.1,hNew.2.2⟩

#print axioms closing_q9_two_five_c2_coupled_cases
end B581Q9TwoFiveC2CoupledSameWord
end UniformCapLeftTailDynamics

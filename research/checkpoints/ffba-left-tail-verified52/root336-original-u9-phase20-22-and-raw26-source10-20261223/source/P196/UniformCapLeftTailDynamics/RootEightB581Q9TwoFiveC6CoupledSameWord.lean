import P196.UniformCapLeftTailDynamics.RootEightB581CommonPhaseTwoSourceTwoSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581C6CoupledQ9SameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFivePhaseEightSameWord

/-! Preserve the original Q9 two-five phase8 data while refining its c6 arm.
The c2 alternative retains the common phase2 source-two result; the c6
alternative retains the complete single-arm phase4/phase6 coupling.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThreeFiveSameWordPredecessor ClosingOpeningSameWordPredecessor
open B581CommonPhaseTwoSourceTwoSameWord
open B581CommonC6FirstTenSameWord B581C6CoupledQ9SameWord
open B581Q9TwoFiveCut B581Q9TwoFivePhaseEight B581Q9TwoFivePhaseEightSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9TwoFiveC6CoupledSameWord

theorem closing_q9_two_five_earlier_coupled_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ9Ten : (Q 9).take 10=q9TwoFivePrefix) :
    ClosingOpeningWholeState Q B n ∧
      (∃ U, Q 7=8::U ∧ PhaseEightTwoFiveCutData (U++[4]) ((Q 9).drop 10)) ∧
      (((Q 7).take 8=[8,11,10,7,8,8,1,2] ∧
        B581CommonPhaseTwoSourceTwoResidual Q 2) ∨
       ((Q 7).take 9=[8,11,10,7,8,8,1,6,10] ∧
        C6PhaseFourSixResidual Q ((Q 7).drop 9) ∧
        C6TwelveActualData Q ((Q 7).drop 9))) := by
  have hOld := closing_q9_two_five_phase8_data Q B n hWhole hQ9Ten
  obtain ⟨U,hQ7,hCut⟩ := hOld.2
  have hTwo (W : List Nat) (d : Nat)
      (hWord : U++[4]=[11,10,7,8,8,1,2,5,5,d]++W) :
      (Q 7).take 8=[8,11,10,7,8,8,1,2] ∧
        B581CommonPhaseTwoSourceTwoResidual Q 2 := by
    have hLength : 7+1≤(U++[4]).length := by
      rw [hWord]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have hTake := phase7_take_from_terminal_four U (U++[4]) 7 rfl hLength
    have hQ7Eight : (Q 7).take 8=[8,11,10,7,8,8,1,2] := by
      simpa only [hQ7,hWord,List.cons_append,List.nil_append,
        List.take_succ_cons,List.take_zero] using hTake
    exact ⟨hQ7Eight,(closing_q7_common_phase2_source_two
      Q B n 2 (Or.inl rfl) hWhole hQ7Eight).2.2⟩
  refine ⟨hWhole,hOld.2,?_⟩
  rcases hCut with ⟨W,hWord,_,_,_⟩ | ⟨W,hWord,_,_,_⟩ | ⟨W,hWord,_,_,_⟩
  · exact Or.inl (hTwo W 2 hWord)
  · exact Or.inl (hTwo W 6 hWord)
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

#print axioms closing_q9_two_five_earlier_coupled_cases
end B581Q9TwoFiveC6CoupledSameWord
end UniformCapLeftTailDynamics

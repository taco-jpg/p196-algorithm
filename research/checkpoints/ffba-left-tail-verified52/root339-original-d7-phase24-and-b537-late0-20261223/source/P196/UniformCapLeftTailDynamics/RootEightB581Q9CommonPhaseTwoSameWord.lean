import P196.UniformCapLeftTailDynamics.RootEightB581CommonPhaseTwoSourceTwoSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFivePhaseEightSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightFourThirteenSameWord

/-! Attach the common phase2/4/6 refinement to both existing Q9 branch cuts.
The phase8 source V=U++[4] is not identified with actual Q7=8::U.
Every fixed take8/take10 is independent of the original parent n.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThreeFiveSameWordPredecessor ClosingOpeningSameWordPredecessor
open B581CommonPhaseTwoZeroSameWord B581CommonPhaseTwoSourceTwoSameWord
open B581Q9TwoFiveCut B581Q9TwoFivePhaseEight B581Q9TwoFivePhaseEightSameWord
open B581Row107PhaseEightFourThirteen B581Row107PhaseEightFourThirteenSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9CommonPhaseTwoSameWord

theorem closing_q9_two_five_common_source_two
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ9Ten : (Q 9).take 10=q9TwoFivePrefix) :
    ClosingOpeningWholeState Q B n ∧
      (∃ U, Q 7=8::U ∧ PhaseEightTwoFiveCutData (U++[4]) ((Q 9).drop 10)) ∧
      ∃ c, (c=2 ∨ c=6) ∧ (Q 7).take 8=[8,11,10,7,8,8,1,c] ∧
        B581CommonPhaseTwoZeroResidual Q c ∧
        B581CommonPhaseTwoSourceTwoResidual Q c := by
  have hOld := closing_q9_two_five_phase8_data Q B n hWhole hQ9Ten
  obtain ⟨U,hQ7,hCut⟩ := hOld.2
  have hTakeCommon : ∃ c, (c=2 ∨ c=6) ∧
      (Q 7).take 8=[8,11,10,7,8,8,1,c] := by
    rcases hCut with ⟨W,hWord,_,_,_⟩ | ⟨W,hWord,_,_,_⟩ | ⟨W,hWord,_,_,_⟩
    · have hLength : 7+1≤(U++[4]).length := by
        rw [hWord]
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have hTake := phase7_take_from_terminal_four U (U++[4]) 7 rfl hLength
      refine ⟨2,Or.inl rfl,?_⟩
      simpa only [hQ7,hWord,List.cons_append,List.nil_append,
        List.take_succ_cons,List.take_zero] using hTake
    · have hLength : 7+1≤(U++[4]).length := by
        rw [hWord]
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have hTake := phase7_take_from_terminal_four U (U++[4]) 7 rfl hLength
      refine ⟨2,Or.inl rfl,?_⟩
      simpa only [hQ7,hWord,List.cons_append,List.nil_append,
        List.take_succ_cons,List.take_zero] using hTake
    · have hLength : 7+1≤(U++[4]).length := by
        rw [hWord]
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have hTake := phase7_take_from_terminal_four U (U++[4]) 7 rfl hLength
      refine ⟨6,Or.inr rfl,?_⟩
      simpa only [hQ7,hWord,List.cons_append,List.nil_append,
        List.take_succ_cons,List.take_zero] using hTake
  obtain ⟨c,hc,hQ7Eight⟩ := hTakeCommon
  have hNew := closing_q7_common_phase2_source_two Q B n c hc hWhole hQ7Eight
  exact ⟨hWhole,hOld.2,c,hc,hQ7Eight,hNew.2.1,hNew.2.2⟩

theorem closing_q9_four_thirteen_common_source_two
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix) :
    ClosingOpeningWholeState Q B n ∧
      (∃ U Z, Q 7=8::U ∧ U++[4]=phase8FourThirteenSourcePrefix++Z ∧
        B581Row107PhaseEightFourThirteenBoundary.PhaseEightFourThirteenResidual
          Z ((Q 9).drop 10)) ∧
      (Q 7).take 8=[8,11,10,7,8,8,1,6] ∧
      B581CommonPhaseTwoZeroResidual Q 6 ∧
      B581CommonPhaseTwoSourceTwoResidual Q 6 := by
  have hOld := closing_q9_four_thirteen_phase8_cut Q B n hWhole hQ9Ten
  obtain ⟨U,Z,hQ7,hWord,hResidual⟩ := hOld.2
  have hLength : 7+1≤(U++[4]).length := by
    rw [hWord]
    simp only [phase8FourThirteenSourcePrefix,List.length_append,
      List.length_cons,List.length_nil]
    omega
  have hTake := phase7_take_from_terminal_four U (U++[4]) 7 rfl hLength
  have hQ7Eight : (Q 7).take 8=[8,11,10,7,8,8,1,6] := by
    simpa only [hQ7,hWord,phase8FourThirteenSourcePrefix,
      List.cons_append,List.nil_append,List.take_succ_cons,List.take_zero] using hTake
  have hNew := closing_q7_common_phase2_source_two Q B n 6 (Or.inr rfl)
    hWhole hQ7Eight
  exact ⟨hWhole,hOld.2,hQ7Eight,hNew.2.1,hNew.2.2⟩

#print axioms closing_q9_two_five_common_source_two
#print axioms closing_q9_four_thirteen_common_source_two
end B581Q9CommonPhaseTwoSameWord
end UniformCapLeftTailDynamics

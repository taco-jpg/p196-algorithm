import P196.UniformCapLeftTailDynamics.RootEightB581CommonC6FirstTenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixC6TwelveFirstTenCut
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixC6TwelveElevenNineCut
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightFourThirteenSameWord

/-! Actual SAME-parent c6 first10 and four-thirteen continuation.
The phase8 extension U++[4] is kept separate from Q7=8::U. Its nonempty
residual is derived from the retained image carry before the take11 cut.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThreeFiveSameWordPredecessor ClosingOpeningSameWordPredecessor
open B581CommonC6FirstTenSameWord B581PhaseFourTenStem
open B581PhaseSixC6TwelveFirstTenCut B581PhaseSixC6TwelveElevenNineCut
open B581Row107PhaseEightFourThirteenBoundary
open B581Row107PhaseEightFourThirteen B581Row107PhaseEightFourThirteenSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581C6CoupledQ9SameWord

def C6TwelveActualData (Q : Nat → List Nat) (R : List Nat) : Prop :=
  ∃ K V, Q 5=7::12::7::5::3::10::9::12::K ∧
    Q 3=12::12::10::6::4::10::8::11::V ∧ C6TwelveFirstTenData V K R

theorem closing_q7_c6_first_ten_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ7Nine : (Q 7).take 9=[8,11,10,7,8,8,1,6,10]) :
    ClosingOpeningWholeState Q B n ∧
      C6PhaseFourSixResidual Q ((Q 7).drop 9) ∧
      C6TwelveActualData Q ((Q 7).drop 9) := by
  have hOld := closing_q7_c6_first_ten_single_arm Q B n hWhole hQ7Nine
  obtain ⟨K,V,hQ5,hQ3,hKState,hKMap,hKExact,hVState,hVData⟩ := hOld.2.2
  have hNew := phase4_phase6_c6_twelve_first_ten_cut V K ((Q 7).drop 9)
    hVState hVData.1 hVData.2 hKState hKMap hKExact
  exact ⟨hWhole,hOld.2.2,K,V,hQ5,hQ3,hNew⟩

theorem closing_q9_four_thirteen_c6_eleven_nine_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix) :
    ClosingOpeningWholeState Q B n ∧
      (∃ U Z, Q 7=8::U ∧ U++[4]=phase8FourThirteenSourcePrefix++Z ∧
        PhaseEightFourThirteenResidual Z ((Q 9).drop 10)) ∧
      (Q 7).take 11=[8,11,10,7,8,8,1,6,10,11,9] ∧
      C6PhaseFourSixResidual Q ((Q 7).drop 9) ∧
      ∃ K V, Q 5=7::12::7::5::3::10::9::12::K ∧
        Q 3=12::12::10::6::4::10::8::11::V ∧
        C6TwelveElevenNineData V K ((Q 7).drop 11) := by
  have hPhase8 := closing_q9_four_thirteen_phase8_cut Q B n hWhole hQ9Ten
  obtain ⟨U,Z,hQ7,hVWord,hZData⟩ := hPhase8.2
  have hZNe : Z≠[] := by
    intro hEmpty
    have hImageEmpty : aligned Z 1 0=[] := by subst Z; rfl
    have hPort : exitCarry ([] : List Nat).reverse 0=1 := by
      simpa only [hImageEmpty] using hZData.image_reverse_one
    have hBad : (0 : Nat)=1 := hPort
    omega
  have hZLength : 1≤Z.length := by
    cases Z with
    | nil => exact False.elim (hZNe rfl)
    | cons z T => exact Nat.succ_le_succ (Nat.zero_le T.length)
  have hVLength : 10+1≤(U++[4]).length := by
    rw [hVWord]
    simp only [phase8FourThirteenSourcePrefix,List.length_append,
      List.length_cons,List.length_nil]
    omega
  have hTake := phase7_take_from_terminal_four U (U++[4]) 10 rfl hVLength
  have hQ7Eleven : (Q 7).take 11=[8,11,10,7,8,8,1,6,10,11,9] := by
    simpa only [hQ7,hVWord,phase8FourThirteenSourcePrefix,
      List.cons_append,List.nil_append,List.take_succ_cons,List.take_zero] using hTake
  have hQ7Word : Q 7=[8,11,10,7,8,8,1,6,10,11,9]++(Q 7).drop 11 := by
    calc
      Q 7=(Q 7).take 11++(Q 7).drop 11 := (List.take_append_drop 11 (Q 7)).symm
      _ =[8,11,10,7,8,8,1,6,10,11,9]++(Q 7).drop 11 :=
        congrArg (fun W : List Nat => W++(Q 7).drop 11) hQ7Eleven
  have hQ7Nine : (Q 7).take 9=[8,11,10,7,8,8,1,6,10] := by
    have hh := congrArg (fun W : List Nat => W.take 9) hQ7Word
    simpa only [List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh
  have hDrop9 : (Q 7).drop 9=11::9::(Q 7).drop 11 := by
    have hh := congrArg (fun W : List Nat => W.drop 9) hQ7Word
    simpa only [List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh
  have hFirst := closing_q7_c6_first_ten_data Q B n hWhole hQ7Nine
  obtain ⟨K,V,hQ5,hQ3,hData⟩ := hFirst.2.2
  have hDataFixed : C6TwelveFirstTenData V K (11::9::(Q 7).drop 11) := by
    simpa only [hDrop9] using hData
  have hNew := phase4_phase6_c6_twelve_eleven_nine_cut
    V K ((Q 7).drop 11) hDataFixed
  exact ⟨hWhole,hPhase8.2,hQ7Eleven,hFirst.2.1,K,V,hQ5,hQ3,hNew⟩

#print axioms closing_q7_c6_first_ten_data
#print axioms closing_q9_four_thirteen_c6_eleven_nine_data
end B581C6CoupledQ9SameWord
end UniformCapLeftTailDynamics

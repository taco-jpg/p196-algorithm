import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q9FourThirteenHeadZeroSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroEightExclusion

/-! Original row107/Q9-four-thirteen/Q11-five refinement after head4
has been excluded. The remaining Q9 head0 branch cannot have following
Q11 head8. Original complete residual records and fixed guards remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107Q9FourThirteenSameWord
open B581Row107Q9FourThirteenHeadZeroSameWord
open B581Row107PhaseTwelveSmallHead B581Row107ZeroEightExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroHeadClassesSameWord

theorem closing_b581_row107_zero_head_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ B581Row107Q9FourThirteenData Q B ∧
      ((Q 9).drop 10).headD 0=0 ∧
      ∀ U : List Nat, (Q 11).drop 10=7::U →
        U.headD 0=4 ∨ U.headD 0=6 ∨ U.headD 0=9 := by
  have hZero := closing_b581_row107_q9_four_thirteen_head_zero
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hData := hZero.2.1
  have hOriginal := hData.earlier.earlier
  let R := ((Q 13).drop 10).tail
  have hR : bounded R := by
    intro z hz
    apply hOriginal.source_suffix_bounded z
    rw [hOriginal.source_nine]
    exact List.mem_cons_of_mem 9 hz
  have hRImage : bounded (aligned R 0 0) := by
    intro z hz
    apply hOriginal.image_suffix_bounded z
    rw [hOriginal.source_image_nine]
    exact List.mem_cons_of_mem 9 hz
  refine ⟨hWhole,hData,hZero.2.2,?_⟩
  intro U hK
  obtain ⟨S,Z,V,hSeven,hSource,hResidual8,hKV,hVState,hVMap,hCoupled⟩ :=
    hData.coupled
  have hTail : V=U := (List.cons.inj (hKV.symm.trans hK)).2
  subst V
  rcases hCoupled with
    ⟨T,A,hZFour,hHZero,hTState,hTMap,hTScan,hAState,hAMap,hAScan⟩ |
    ⟨T,A,hZSix,hHFour,hTState,hTMap,hTScan,hAState,hAMap,hAScan⟩
  · obtain ⟨x,D,hUWord,hCases⟩ :=
      complete_phase12_state_one_head_cases U R hVState hVMap hR hRImage
        hOriginal.source_terminal_six hOriginal.source_tail_reverse
        hOriginal.image_tail_reverse
    rcases hCases with ⟨hx,_⟩ | ⟨hx,_⟩ | ⟨hx,_⟩ | ⟨hx,_⟩
    · exact Or.inl (by simpa only [hUWord,hx,List.headD_cons])
    · exact Or.inr (Or.inl (by simpa only [hUWord,hx,List.headD_cons]))
    · have hUEight : U=8::D := by simpa only [hx] using hUWord
      exact False.elim (phase8_phase10_phase12_zero_eight_impossible T A D R
        hTState hTMap hTScan hAState
        (by simpa only [hUEight,List.cons_append] using hAMap)
        (by simpa only [hUEight,List.cons_append] using hAScan)
        (by simpa only [hUEight] using hVState)
        (by simpa only [hUEight] using hVMap)
        hR hRImage hOriginal.source_terminal_six
        hOriginal.source_tail_reverse hOriginal.image_tail_reverse)
    · exact Or.inr (Or.inr (by simpa only [hUWord,hx,List.headD_cons]))
  · have hBad : (4 : Nat)=0 := by
      simpa only [hHFour,List.headD_cons] using hZero.2.2
    omega

#print axioms closing_b581_row107_zero_head_cases
end B581Row107ZeroHeadClassesSameWord
end UniformCapLeftTailDynamics

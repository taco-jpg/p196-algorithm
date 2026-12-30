import P196.UniformCapLeftTailDynamics.RootEightB581Row107FourThirteenFourSixExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581Row107FourThirteenFourNineExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveSmallHead
import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q9FourThirteenSameWord

/-! Under the SAME original Q9D/Q11-survivorFive parent, Q9 residual
head4 leaves only following Q11 residual head4 or8. Every earlier
complete map, endpoint alternative, and fixed-cut guard remains returned.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources
open B581Row107Q11SurvivorNext B581Row107PhaseEightFourThirteen
open B581Row107Q9FourThirteenSameWord B581Row107PhaseTwelveSmallHead
open B581Row107FourThirteenFourSixExclusion B581Row107FourThirteenFourNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107FourThirteenFourHeadSameWord

theorem closing_b581_row107_q9_four_thirteen_four_head_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ B581Row107Q9FourThirteenData Q B ∧
      ∀ U : List Nat, (Q 11).drop 10=7::U →
        ((Q 9).drop 10).headD 0=4 →
          U.headD 0=4 ∨ U.headD 0=8 := by
  have hData := (closing_b581_row107_q9_four_thirteen_refinement
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten).2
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
  refine ⟨hWhole,hData,?_⟩
  intro U hK hFour
  obtain ⟨S,Z,V,hSeven,hSource,hResidual8,hKV,hVState,hVMap,hCoupled⟩ :=
    hData.coupled
  have hTail : V=U := (List.cons.inj (hKV.symm.trans hK)).2
  have hNotSix := four_thirteen_coupled_four_not_six
    Z ((Q 9).drop 10) V R hCoupled hVState hVMap hR hRImage
    hOriginal.source_terminal_six hOriginal.source_tail_reverse
    hOriginal.image_tail_reverse hFour
  have hNotNine := four_thirteen_coupled_four_not_nine
    Z ((Q 9).drop 10) V hCoupled hFour
  obtain ⟨x,D,hVword,hCases⟩ :=
    complete_phase12_state_one_head_cases V R hVState hVMap hR hRImage
      hOriginal.source_terminal_six hOriginal.source_tail_reverse
      hOriginal.image_tail_reverse
  have hVHeads : V.headD 0=4 ∨ V.headD 0=8 := by
    rcases hCases with ⟨hx,_⟩ | ⟨hx,_⟩ | ⟨hx,_⟩ | ⟨hx,_⟩
    · exact Or.inl (by simpa only [hVword,hx,List.headD_cons])
    · exact False.elim (hNotSix (by simpa only [hVword,hx,List.headD_cons]))
    · exact Or.inr (by simpa only [hVword,hx,List.headD_cons])
    · exact False.elim (hNotNine (by simpa only [hVword,hx,List.headD_cons]))
  simpa only [hTail] using hVHeads

end B581Row107FourThirteenFourHeadSameWord
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107FourThirteenFourHeadSameWord.closing_b581_row107_q9_four_thirteen_four_head_cases

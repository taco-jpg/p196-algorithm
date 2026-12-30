import P196.UniformCapLeftTailDynamics.RootEightB581Row107FourFourResidual
import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q9FourThirteenSameWord

/-! The original Q9D/Q11-survivorFive parent supplies the exact deeper
head4/head4 residual. The same Q7 extension, Q9 suffix, Q11 suffix,
Q13 suffix, independent fixed cuts, and every earlier endpoint survive.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources
open B581Row107Q11SurvivorNext B581Row107PhaseEightFourThirteen
open B581Row107Q9FourThirteenSameWord B581Row107FourFourResidual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107FourFourSameWord

theorem closing_b581_row107_q9_four_thirteen_four_four_residual
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ B581Row107Q9FourThirteenData Q B ∧
      ∀ U : List Nat, (Q 11).drop 10=7::U →
        ((Q 9).drop 10).headD 0=4 → U.headD 0=4 →
          ∃ S Z T A D, Q 7=8::S ∧ S++[4]=phase8FourThirteenSourcePrefix++Z ∧
            Z=6::T ∧ (Q 9).drop 10=4::A ∧ U=4::D ∧
            FourFourResidualData T A D (((Q 13).drop 10).tail) := by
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
  intro U hK hHFour hUFour
  obtain ⟨S,Z,V,hSeven,hSource,hResidual8,hKV,hVState,hVMap,hCoupled⟩ :=
    hData.coupled
  have hTail : V=U := (List.cons.inj (hKV.symm.trans hK)).2
  have hVFour : V.headD 0=4 := by simpa only [hTail] using hUFour
  rcases hCoupled with
    ⟨T,A,hZ,hZero,hTState,hTMap,hTExact,hAState,hAMap,hAExact⟩ |
    ⟨T,A,hZ,hFour,hTState,hTMap,hTExact,hAState,hAMap,hAExact⟩
  · have hBad : (0:Nat)=4 := by
      simpa only [hZero,List.headD_cons] using hHFour
    omega
  · cases V with
    | nil =>
      change (0:Nat)=4 at hVFour
      omega
    | cons v D =>
      have hv : v=4 := by simpa only [List.headD_cons] using hVFour
      have hRaw := phase8_phase10_phase12_four_four_residual T A D R
        hTState hTMap hAState
        (by simpa only [hv] using hAMap)
        (by simpa only [hv] using hVState)
        (by simpa only [hv] using hVMap)
        hR hRImage hOriginal.source_terminal_six
        hOriginal.source_tail_reverse hOriginal.image_tail_reverse
      have hUword : U=4::D := by simpa only [hv] using hTail.symm
      exact ⟨S,Z,T,A,D,hSeven,hSource,hZ,hFour,hUword,hRaw⟩

end B581Row107FourFourSameWord
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107FourFourSameWord.closing_b581_row107_q9_four_thirteen_four_four_residual

import P196.UniformCapLeftTailDynamics.RootEightB581Row107FourThirteenFourNineExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q9FourThirteenSameWord

/-! The actual Q9D head4 / Q11 following-head9 exclusion.
The complete earlier whole-parent record is returned first.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources
open B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen
open B581Row107Q9FourThirteenSameWord
open B581Row107FourThirteenFourNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107FourThirteenFourNineSameWord

theorem closing_b581_row107_q9_four_thirteen_four_not_nine
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ B581Row107Q9FourThirteenData Q B ∧
      ∀ U : List Nat, (Q 11).drop 10=7::U →
        ((Q 9).drop 10).headD 0=4 → U.headD 0≠9 := by
  have hData := (closing_b581_row107_q9_four_thirteen_refinement
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten).2
  refine ⟨hWhole,hData,?_⟩
  intro U hK hFour
  obtain ⟨S,Z,V,hSeven,hSource,hResidual8,hKV,hVState,hVMap,hCoupled⟩ :=
    hData.coupled
  have hTail : V=U := (List.cons.inj (hKV.symm.trans hK)).2
  have hExclusion := four_thirteen_coupled_four_not_nine Z ((Q 9).drop 10) V
    hCoupled hFour
  simpa only [hTail] using hExclusion

end B581Row107FourThirteenFourNineSameWord
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107FourThirteenFourNineSameWord.closing_b581_row107_q9_four_thirteen_four_not_nine

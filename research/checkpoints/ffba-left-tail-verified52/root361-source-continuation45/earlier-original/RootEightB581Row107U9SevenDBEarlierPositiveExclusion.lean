import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDBEarlierPositivePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DBEarlierPositiveChainExclusion

/-! Exclude the selected earlier-B antecedent in the SAME original carrier.
The two zero following ports are the exact antecedent already retained by
the original producer. All earlier records and original guards remain.
This does not exclude the entire common-D guard block.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581DBEarlierPositiveTwentyCoupling B581DBEarlierPositiveChainExclusion
open B581Row107U9SevenDBEarlierPositivePhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDBEarlierPositiveExclusion

/-- The positive earlier record supplies the exact same words and maps.
The bounded phase22 tail is extracted from its retained complete image. -/
theorem earlier_positive_data_impossible
    (T C U R F N : List Nat) (e20 : Nat)
    (h : EarlierPositiveHeadsData T C U R F N e20) : False := by
  have hWhole22 :
      aligned ((12+e20)::C) 1 1=7::aligned C 1 1 := by
    rw [h.phase20_one,aligned_cons,h.phase21_tail_zero] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hImage22 : bounded (aligned C 1 1) := fun z hz =>
    h.earlier.image22_bounded z
      (by rw [hWhole22]; exact List.mem_cons_of_mem 7 hz)
  have hTr : exitCarry T.reverse 0=1 :=
    h.earlier.phase19_reverse.trans h.phase20_one
  exact phase20_to_phase26_positive_impossible
    T C U.tail R.tail F.tail
    h.earlier.bounded19 h.earlier.bounded21_tail
    h.following23_bounded h.following25_bounded h.following27_bounded
    h.earlier.image20_bounded hImage22
    h.following24_image_bounded h.following26_image_bounded
    hTr h.phase21_tail_zero h.following25_reverse h.following27_reverse
    h.following23_state h.phase20_positive_map h.phase22_residual
    h.phase24_residual h.phase26_residual

theorem original_b_earlier_positive_cut_impossible
    (Q : Nat → List Nat) (hCut : OriginalDBEarlierPositiveCutData Q) : False := by
  exact earlier_positive_data_impossible _ _ _ _ _ _ _ hCut.coupled

structure U9SevenDBEarlierPositiveExclusionOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDBEarlierPositiveOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ¬ (exitCarry ((Q 31).drop 6).tail.tail.reverse 0=0 ∧
         exitCarry ((Q 33).drop 6).tail.tail.reverse 1=0)

/-- Only the selected pair of zero following ports is excluded.
The complete original carrier and all its earlier records are retained. -/
theorem closing_b581_row107_u9_seven_d_b_earlier_positive_exclusion
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDBEarlierPositiveExclusionOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_b_earlier_positive_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hBoth
  have hCut := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne
    hBoth.1 hBoth.2
  exact original_b_earlier_positive_cut_impossible Q hCut

#print axioms earlier_positive_data_impossible
#print axioms original_b_earlier_positive_cut_impossible
#print axioms closing_b581_row107_u9_seven_d_b_earlier_positive_exclusion
end B581Row107U9SevenDBEarlierPositiveExclusion
end UniformCapLeftTailDynamics

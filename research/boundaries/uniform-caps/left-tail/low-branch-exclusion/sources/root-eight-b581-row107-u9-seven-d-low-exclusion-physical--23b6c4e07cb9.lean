import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDCommonPositiveCarryPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDSourceElevenTwelvePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DLowElevenZeroCompleteCoupling
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDBEarlierPositiveExclusion

/-! The SAME original low-eleven zero-following arm is excluded by its
earlier phase31/33 zero carries. Complete common-D, source-eleven/twelve
and earlier-B records remain. No later LOW phase46--54 supplier is used.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenDCommonPositiveCarryPhysical
open B581Row107U9SevenDSourceElevenTwelvePhysical
open B581DLowElevenZeroCompleteCoupling
open B581Row107U9SevenDBEarlierPositiveExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDLowExclusionPhysical

theorem low_eleven_zero_complete_cut_impossible
    (Q : Nat → List Nat)
    (hLow : LowElevenZeroCompleteData
      ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
      ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
      (((Q 40).drop 4).headD 0))
    (hNotZeroZero :
      ¬ (exitCarry ((Q 31).drop 6).tail.tail.reverse 0=0 ∧
         exitCarry ((Q 33).drop 6).tail.tail.reverse 1=0)) : False := by
  exact hNotZeroZero ⟨hLow.following31_reverse,hLow.following33_reverse⟩

structure U9SevenDLowExclusionOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  common : U9SevenDCommonPositiveCarryOriginalData Q B
  earlier : U9SevenDSourceElevenTwelveOriginalData Q B
  positive_excluded : U9SevenDBEarlierPositiveExclusionOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ¬ (((Q 35).drop 6).tail.headD 0=11 ∧
         exitCarry ((Q 35).drop 6).tail.tail.reverse 1=0)

theorem closing_b581_row107_u9_seven_d_low_exclusion_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDLowExclusionOriginalData Q B := by
  have hCommon := closing_b581_row107_u9_seven_d_common_positive_carry_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hKeep := closing_b581_row107_u9_seven_d_source_eleven_twelve_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hExcluded := closing_b581_row107_u9_seven_d_b_earlier_positive_exclusion
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { common := hCommon.2.2, earlier := hKeep.2.2,
      positive_excluded := hExcluded.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hLow
  have hEarly := hCommon.2.2.late X hThree hFourthEleven hPZero hZOne
  have hOld := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne
  have hCoupled := low_eleven_zero_complete_coupling
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0)
    hEarly.fifteen_sixteen hOld.complete hEarly.phase31_second hLow.1 hLow.2
  exact low_eleven_zero_complete_cut_impossible Q hCoupled
    (hExcluded.2.2.late X hThree hFourthEleven hPZero hZOne)

end B581Row107U9SevenDLowExclusionPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDLowExclusionPhysical.low_eleven_zero_complete_cut_impossible
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDLowExclusionPhysical.closing_b581_row107_u9_seven_d_low_exclusion_physical

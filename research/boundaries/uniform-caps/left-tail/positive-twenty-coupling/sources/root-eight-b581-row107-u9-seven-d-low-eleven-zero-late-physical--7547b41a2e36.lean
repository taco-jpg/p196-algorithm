import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDCommonPositiveCarryPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDSourceElevenTwelvePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DLowElevenZeroCompleteCoupling
import P196.UniformCapLeftTailDynamics.RootEightB581DLowSevenOriginalFortySixFortyEight

/-! SAME-original low-eleven zero-carry continuation through phase46/48.
All original caller guards and complete records remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenDCommonPositiveCarryPhysical
open B581Row107U9SevenDSourceElevenTwelvePhysical
open B581DLowElevenZeroCompleteCoupling B581DLowSevenPhaseFortyFour
open B581DLowSevenOriginalFortySixFortyEight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDLowElevenZeroLatePhysical

structure U9SevenDLowElevenZeroLateCutData (Q : Nat → List Nat) : Prop where
  common : U9SevenDCommonPositiveCarryCutData Q
  earlier : U9SevenDSourceElevenTwelveCutData Q
  coupled : LowElevenZeroCompleteData
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0)
  phase44 : LowSevenFortyFourData
    ((Q 37).drop 6) ((Q 39).drop 5) ((Q 41).drop 5)
    ((Q 43).drop 4) ((Q 45).drop 4) (((Q 40).drop 4).headD 0)
  phase46_48 : LowSevenOriginalFortySixFortyEightData Q
    ((Q 37).drop 6) ((Q 39).drop 5) ((Q 41).drop 5)
    (((Q 40).drop 4).headD 0)

structure U9SevenDLowElevenZeroLateOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  common : U9SevenDCommonPositiveCarryOriginalData Q B
  earlier : U9SevenDSourceElevenTwelveOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 35).drop 6).tail.headD 0=11 →
      exitCarry ((Q 35).drop 6).tail.tail.reverse 1=0 →
      U9SevenDLowElevenZeroLateCutData Q

theorem closing_b581_row107_u9_seven_d_low_eleven_zero_late_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDLowElevenZeroLateOriginalData Q B := by
  have hCommon := closing_b581_row107_u9_seven_d_common_positive_carry_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hKeep := closing_b581_row107_u9_seven_d_source_eleven_twelve_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { common := hCommon.2.2, earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hEleven hFollowingZero
  have hOld := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne
  have hEarly := hCommon.2.2.late X hThree hFourthEleven hPZero hZOne
  have hCoupled := low_eleven_zero_complete_coupling
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0)
    hEarly.fifteen_sixteen hOld.complete hEarly.phase31_second hEleven hFollowingZero
  have h44 := low_seven_complete_phase44
    ((Q 37).drop 6) ((Q 39).drop 5) ((Q 41).drop 5)
    ((Q 43).drop 4) ((Q 45).drop 4) (((Q 40).drop 4).headD 0) hCoupled.later
  have h46_48 := low_seven_original_phase46_phase48_complete Q
    ((Q 37).drop 6) ((Q 39).drop 5) ((Q 41).drop 5)
    (((Q 40).drop 4).headD 0) hOld.original_d h44
  exact
    { common := hEarly
      earlier := hOld
      coupled := hCoupled
      phase44 := h44
      phase46_48 := h46_48 }

end B581Row107U9SevenDLowElevenZeroLatePhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDLowElevenZeroLatePhysical.closing_b581_row107_u9_seven_d_low_eleven_zero_late_physical

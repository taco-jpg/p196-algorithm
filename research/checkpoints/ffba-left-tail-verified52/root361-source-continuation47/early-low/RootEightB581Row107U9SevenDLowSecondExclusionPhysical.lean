import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDCommonPositiveCarryPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDBEarlierPositiveExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581DEarlySecondElevenPorts

/-! The SAME original phase35 second coefficient11 is impossible.
Only the earlier full phase32/34 maps force the forbidden zero pair.
No following35-zero premise or later LOW supplier is introduced.
The complete necessary common-D and earlier-B original records remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581DPhaseThirtyOneFifteenSixteenCut
open B581Row107U9SevenDCommonPositiveCarryPhysical
open B581Row107U9SevenDBEarlierPositiveExclusion
open B581DEarlySecondElevenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDLowSecondExclusionPhysical

theorem fifteen_sixteen_second_eleven_zero_ports
    (W V P Z : List Nat)
    (hEarly : FifteenSixteenSourceData W V P Z)
    (hWHead : W.tail.headD 0=16)
    (hPHead : P.tail.headD 0=11) :
    exitCarry W.tail.tail.reverse 0=0 ∧
      exitCarry V.tail.tail.reverse 1=0 := by
  exact phase32_phase34_second_eleven_zero_ports W V P
    hEarly.earlier.tail31_bounded hEarly.earlier.tail33_bounded
    hEarly.earlier.image32_tail_bounded hEarly.earlier.image34_tail_bounded
    hWHead hPHead hEarly.target33_reverse
    hEarly.earlier.phase32_tail_map hEarly.earlier.phase34_tail_map

structure U9SevenDLowSecondExclusionOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  common : U9SevenDCommonPositiveCarryOriginalData Q B
  positive_excluded : U9SevenDBEarlierPositiveExclusionOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 35).drop 6).tail.headD 0≠11

theorem closing_b581_row107_u9_seven_d_low_second_exclusion_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDLowSecondExclusionOriginalData Q B := by
  have hCommon := closing_b581_row107_u9_seven_d_common_positive_carry_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hExcluded := closing_b581_row107_u9_seven_d_b_earlier_positive_exclusion
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hCommon.1,hCommon.2.1,
    { common := hCommon.2.2, positive_excluded := hExcluded.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hEleven
  have hEarly := hCommon.2.2.late X hThree hFourthEleven hPZero hZOne
  have hPorts := fifteen_sixteen_second_eleven_zero_ports
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    hEarly.fifteen_sixteen hEarly.phase31_second hEleven
  exact (hExcluded.2.2.late X hThree hFourthEleven hPZero hZOne) hPorts

end B581Row107U9SevenDLowSecondExclusionPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDLowSecondExclusionPhysical.fifteen_sixteen_second_eleven_zero_ports
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDLowSecondExclusionPhysical.closing_b581_row107_u9_seven_d_low_second_exclusion_physical

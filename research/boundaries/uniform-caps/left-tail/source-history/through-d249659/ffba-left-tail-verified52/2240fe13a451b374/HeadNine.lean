import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDHeadNineFollowingScanPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseTwentyFourTwentySixZeroPhysical

/-! Exclude the SAME original D head9 branch using its retained zero
phase27/29 ports and the full original phase24/26 carry obstruction.
Both entire original producers remain in the return record. No q21
assumption, source-head case, or stronger original caller is added.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenDHeadNineFollowingScanPhysical
open B581Row107U9SevenPhaseTwentyFourTwentySixZeroPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDHeadNineExclusionPhysical

structure U9SevenDHeadNineExclusionOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDHeadNineFollowingScanOriginalData Q B
  phase24_phase26 : U9SevenPhaseTwentyFourTwentySixZeroOriginalData Q B
  head_nine_impossible : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 37).drop 6).headD 0≠9

theorem closing_b581_row107_u9_seven_d_head_nine_exclusion
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDHeadNineExclusionOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_head_nine_following_scan_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hZero := closing_b581_row107_u9_seven_phase24_phase26_zero_exclusion
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2
      phase24_phase26 := hZero.2.2
      head_nine_impossible := ?_ }⟩
  intro X hThree hEleven hPZero hZOne hNine
  have hCut := hKeep.2.2.late X hThree hEleven hPZero hZOne hNine
  have hSZero : exitCarry ((Q 27).drop 9).reverse 1=0 :=
    hCut.earlier.earlier.phase27_tail_reverse
  have hVZero : exitCarry ((Q 29).drop 9).reverse 1=0 :=
    hCut.earlier.earlier.phase29_tail_reverse
  have hQZero : exitCarry ((Q 21).drop 11).reverse 1=0 := by
    rcases hZero.2.2.earlier.carry_relation X hThree with hLeft | hRight
    · exact hLeft.1
    · have hImpossible : 0+0=1 := by
        simpa only [hVZero,hSZero] using hRight.2
      omega
  exact hZero.2.2.zero_ports_impossible X hThree hQZero hSZero

#print axioms closing_b581_row107_u9_seven_d_head_nine_exclusion
end B581Row107U9SevenDHeadNineExclusionPhysical
end UniformCapLeftTailDynamics

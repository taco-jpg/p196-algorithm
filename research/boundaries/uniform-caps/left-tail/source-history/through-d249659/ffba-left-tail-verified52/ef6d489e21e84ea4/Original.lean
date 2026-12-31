import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDHeadTenPositiveZeroPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenFirstRowFollowing

/-! SAME original phase21-zero continuation. The full existing original record
and every original guard remain. The new conditional result retains all
phase36/38/40/42 residual maps and the accepted following-port obstruction.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenDHeadTenPositiveZeroPhysical
open B581DHeadTenFirstRowFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDPhaseTwentyOneZeroFollowingPhysical

abbrev OriginalPhaseTwentyOneZeroFollowingData (Q : Nat → List Nat) : Prop :=
  FirstRowFollowingData
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0)

structure U9SevenDPhaseTwentyOneZeroFollowingCutData
    (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDHeadTenPositiveZeroCutData Q
  zero_following :
    exitCarry ((Q 21).drop 11).reverse 1=0 →
    OriginalPhaseTwentyOneZeroFollowingData Q

structure U9SevenDPhaseTwentyOneZeroFollowingOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDHeadTenPositiveZeroOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 43).drop 4).headD 0=11 →
      U9SevenDPhaseTwentyOneZeroFollowingCutData Q

theorem closing_b581_row107_u9_seven_d_phase21_zero_following_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDPhaseTwentyOneZeroFollowingOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_head_ten_positive_zero_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hSourceEleven
  have hOld := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne hSourceEleven
  refine { earlier := hOld, zero_following := ?_ }
  intro hQZero
  obtain ⟨hRaw,hVZero,hW15,hAOne,hV6,hBZero,hP9,hCOne,hZFour⟩ :=
    hOld.phase21_zero_predecessors hQZero
  exact phase37_four_following_complete
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0) hRaw hZFour

end B581Row107U9SevenDPhaseTwentyOneZeroFollowingPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDPhaseTwentyOneZeroFollowingPhysical.closing_b581_row107_u9_seven_d_phase21_zero_following_physical

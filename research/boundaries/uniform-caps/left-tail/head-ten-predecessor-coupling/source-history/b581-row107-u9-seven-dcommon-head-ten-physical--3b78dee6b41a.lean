import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDCommonPositiveCarryPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDHeadNineExclusionPhysical

/-! The SAME common original D guards force phase37 head10.
The entire common carry producer and head9 exclusion producer remain.
No phase43 source11 premise is introduced. The later zero/zero arm is
not excluded by this composition. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenDCommonPositiveCarryPhysical
open B581Row107U9SevenDHeadNineExclusionPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDCommonHeadTenPhysical

structure U9SevenDCommonHeadTenCutData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDCommonPositiveCarryCutData Q
  phase37_head : ((Q 37).drop 6).headD 0=10
  phase35_tail_reverse : exitCarry ((Q 35).drop 6).tail.reverse 1=1
  word37 : (Q 37).drop 6=10::((Q 37).drop 6).tail

structure U9SevenDCommonHeadTenOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDCommonPositiveCarryOriginalData Q B
  head_nine : U9SevenDHeadNineExclusionOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      U9SevenDCommonHeadTenCutData Q

theorem closing_b581_row107_u9_seven_d_common_head_ten_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDCommonHeadTenOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_common_positive_carry_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hNine := closing_b581_row107_u9_seven_d_head_nine_exclusion
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2, head_nine := hNine.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne
  have hOld := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne
  have hNotNine := hNine.2.2.head_nine_impossible
    X hThree hFourthEleven hPZero hZOne
  have hTen : ((Q 37).drop 6).headD 0=10 := by
    rcases hOld.phase37_cases with hN | hT
    · exact False.elim (hNotNine hN)
    · exact hT
  have hSum : 10=9+exitCarry ((Q 35).drop 6).tail.reverse 1 := by
    simpa only [hTen,List.headD_cons] using
      (congrArg (fun A : List Nat => A.headD 0) hOld.fifteen_sixteen.word37)
  have hPort : exitCarry ((Q 35).drop 6).tail.reverse 1=1 := by omega
  have hWord : (Q 37).drop 6=10::((Q 37).drop 6).tail := by
    simpa only [hPort,Nat.reduceAdd] using hOld.fifteen_sixteen.word37
  exact { earlier := hOld, phase37_head := hTen,
    phase35_tail_reverse := hPort, word37 := hWord }

#print axioms closing_b581_row107_u9_seven_d_common_head_ten_physical
end B581Row107U9SevenDCommonHeadTenPhysical
end UniformCapLeftTailDynamics

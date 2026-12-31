import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDHeadNineEarlierPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenLateTwentyEightPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DHeadNinePhaseThirtyStateSeven

/-! The SAME original D/head9 phase29 state fixes the earlier following
carry pair to one/zero. Both entire predecessor records, the complete
phase30 cut, all later cuts and the full residual maps remain retained.
The original branch hypotheses stay inside the late record.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581Row107U9SevenDHeadNineEarlierPhysical
open B581Row107U9SevenLateTwentyEightPhysical
open B581DHeadNinePhaseThirtyStateSeven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDHeadNineStateSevenPhysical

structure U9SevenDHeadNineStateSevenCutData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDHeadNineEarlierCutData Q
  phase30_cut : PhaseThirtyStateSevenData
    ((Q 29).drop 9) ((Q 31).drop 6).tail.tail
  following31_reverse_one : exitCarry ((Q 31).drop 6).tail.tail.reverse 0=1
  following33_reverse_zero : exitCarry ((Q 33).drop 6).tail.tail.reverse 1=0
  word33 : (Q 33).drop 6=7::6::((Q 33).drop 6).tail.tail
  word35 : (Q 35).drop 6=11::9::((Q 35).drop 6).tail.tail
  map32_following :
    paddedScan (aligned ((Q 31).drop 6).tail.tail 1 0) 1 0
      (2+exitCarry (aligned ((Q 31).drop 6).tail.tail 1 0).reverse 0) 8=
        ((Q 33).drop 6).tail.tail++[16]
  map34_following :
    paddedScan (aligned ((Q 33).drop 6).tail.tail 0 1) 1 1
      (2+exitCarry (aligned ((Q 33).drop 6).tail.tail 0 1).reverse 1) 4=
        ((Q 35).drop 6).tail.tail++[10]
  state33_following :
    Terminal16State (((Q 33).drop 6).tail.tail++[16,16]) 3
  state35_following :
    Terminal16State (((Q 35).drop 6).tail.tail++[10,13]) 3

structure U9SevenDHeadNineStateSevenOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDHeadNineEarlierOriginalData Q B
  phase28 : U9SevenLateTwentyEightOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 37).drop 6).headD 0=9 →
      U9SevenDHeadNineStateSevenCutData Q

theorem closing_b581_row107_u9_seven_d_head_nine_state_seven_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDHeadNineStateSevenOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_head_nine_earlier_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hTwentyEight := closing_b581_row107_u9_seven_late_twenty_eight_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2, phase28 := hTwentyEight.2.2, late := ?_ }⟩
  intro X hThree hEleven hPZero hZOne hNine
  have hCut := hKeep.2.2.late X hThree hEleven hPZero hZOne hNine
  obtain ⟨T,hBridge,h27,h29,hDrop,hTake,hW,hImage28,hT,hLength,
    hs,hState,hFrame,hExact28⟩ := hTwentyEight.2.2.late X hThree
  have hTActual : bounded ((Q 29).drop 9) := by
    simpa only [hDrop] using hT
  have hStateActual : Terminal16State (((Q 29).drop 9)++[10,13]) 7 := by
    simpa only [hDrop,hCut.phase27_tail_reverse,Nat.add_zero] using hState
  have hThirty := phase30_state_seven_following_cut
    ((Q 29).drop 9) ((Q 31).drop 6).tail.tail
    hTActual hCut.phase30_image_bounded hCut.earlier_cut.following31_bounded
    hStateActual hCut.phase29_tail_reverse hCut.phase30_following_map
  have hAOne : exitCarry ((Q 31).drop 6).tail.tail.reverse 0=1 :=
    hThirty.output_reverse
  have hUZero : exitCarry ((Q 33).drop 6).tail.tail.reverse 1=0 := by
    have hh := hCut.earlier_cut.carry_correlation
    rw [hAOne] at hh
    omega
  refine
    { earlier := hCut
      phase30_cut := hThirty
      following31_reverse_one := hAOne
      following33_reverse_zero := hUZero
      word33 := ?_
      word35 := ?_
      map32_following := ?_
      map34_following := ?_
      state33_following := ?_
      state35_following := ?_ }
  · simpa only [hAOne,Nat.reduceAdd] using hCut.earlier_cut.word33
  · simpa only [hAOne,hUZero,Nat.reduceMul,Nat.reduceAdd]
      using hCut.earlier_cut.word35
  · simpa only [hAOne,Nat.reduceAdd] using hCut.earlier_cut.map32_following
  · simpa only [hAOne,hUZero,Nat.reduceMul,Nat.reduceAdd]
      using hCut.earlier_cut.map34_following
  · simpa only [hAOne,Nat.reduceAdd] using hCut.earlier_cut.state33_following
  · simpa only [hAOne,hUZero,Nat.reduceMul,Nat.reduceAdd]
      using hCut.earlier_cut.state35_following

end B581Row107U9SevenDHeadNineStateSevenPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDHeadNineStateSevenPhysical.closing_b581_row107_u9_seven_d_head_nine_state_seven_physical

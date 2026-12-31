import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDHeadNineStateSevenPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DHeadNineFollowingScanExclusion

/-! The SAME original head9 history excludes the phase29 following head7.
The output zero port is derived from the retained complete phase35 word,
not added to the caller. All earlier records, states and maps are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open B581Row107U9SevenDHeadNineStateSevenPhysical
open B581DHeadNineFollowingScanExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDHeadNineFollowingScanPhysical

structure U9SevenDHeadNineFollowingScanCutData
    (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDHeadNineStateSevenCutData Q
  following_cut : HeadNineFollowingScanData
    ((Q 31).drop 6).tail.tail
    ((Q 33).drop 6).tail.tail
    ((Q 35).drop 6).tail.tail
  following35_reverse_zero :
    exitCarry ((Q 35).drop 6).tail.tail.reverse 1=0
  phase29_head_not_seven : ((Q 29).drop 9).headD 0≠7
  phase29_head_cases : ((Q 29).drop 9).headD 0=6 ∨
    ((Q 29).drop 9).headD 0=8 ∨ ((Q 29).drop 9).headD 0=9
  following31_head_cases : ((Q 31).drop 6).tail.tail.headD 0=11 ∨
    ((Q 31).drop 6).tail.tail.headD 0=14 ∨
    ((Q 31).drop 6).tail.tail.headD 0=15 ∨
    ((Q 31).drop 6).tail.tail.headD 0=16

structure U9SevenDHeadNineFollowingScanOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDHeadNineStateSevenOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 37).drop 6).headD 0=9 →
      U9SevenDHeadNineFollowingScanCutData Q

theorem closing_b581_row107_u9_seven_d_head_nine_following_scan_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDHeadNineFollowingScanOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_head_nine_state_seven_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hEleven hPZero hZOne hNine
  have hCut := hKeep.2.2.late X hThree hEleven hPZero hZOne hNine
  have hOutputQuotient :
      (9+exitCarry ((Q 35).drop 6).tail.tail.reverse 1)/10=0 := by
    have hh := hCut.earlier.earlier_cut.tail35_reverse
    rw [hCut.word35] at hh
    simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hh
  have hOutputZero : exitCarry ((Q 35).drop 6).tail.tail.reverse 1=0 := by
    omega
  have hScans := following_scans_exclude_twelve_thirteen
    ((Q 31).drop 6).tail.tail ((Q 33).drop 6).tail.tail
    ((Q 35).drop 6).tail.tail
    hCut.earlier.earlier_cut.following31_bounded
    hCut.earlier.earlier_cut.image32_following_bounded
    hCut.earlier.earlier_cut.following33_bounded
    hCut.earlier.earlier_cut.image34_following_bounded
    hCut.earlier.earlier_cut.following35_bounded
    hCut.following33_reverse_zero hOutputZero
    hCut.map32_following hCut.map34_following
  have hTailBit : exitCarry ((Q 29).drop 9).tail.reverse 1≤1 :=
    exit_bound ((Q 29).drop 9).tail.reverse 1 (by decide)
      (fun y hy => hCut.phase30_cut.source_tail_bounded y (List.mem_reverse.mp hy))
  have hOutputHead :
      ((Q 31).drop 6).tail.tail.headD 0=
        2*((Q 29).drop 9).headD 0+
          exitCarry ((Q 29).drop 9).tail.reverse 1-2 := by
    have hh := congrArg (fun L : List Nat => L.headD 0)
      hCut.phase30_cut.output_word
    simpa only [List.headD_cons] using hh
  have hNotSeven : ((Q 29).drop 9).headD 0≠7 := by
    intro hSeven
    have hh := hOutputHead
    rw [hSeven] at hh
    have hCases : ((Q 31).drop 6).tail.tail.headD 0=12 ∨
        ((Q 31).drop 6).tail.tail.headD 0=13 := by
      omega
    rcases hCases with hTwelve | hThirteen
    · exact hScans.source_head_not_twelve hTwelve
    · exact hScans.source_head_not_thirteen hThirteen
  have hSourceCases : ((Q 29).drop 9).headD 0=6 ∨
      ((Q 29).drop 9).headD 0=8 ∨ ((Q 29).drop 9).headD 0=9 := by
    have hLower := hCut.phase30_cut.source_head_lower
    have hUpper := hCut.phase30_cut.source_head_upper
    omega
  have hFollowingCases : ((Q 31).drop 6).tail.tail.headD 0=11 ∨
      ((Q 31).drop 6).tail.tail.headD 0=14 ∨
      ((Q 31).drop 6).tail.tail.headD 0=15 ∨
      ((Q 31).drop 6).tail.tail.headD 0=16 := by
    have hLower := hCut.phase30_cut.output_head_lower
    have hUpper := hCut.phase30_cut.output_head_upper
    have hNotTwelve := hScans.source_head_not_twelve
    have hNotThirteen := hScans.source_head_not_thirteen
    omega
  exact
    { earlier := hCut
      following_cut := hScans
      following35_reverse_zero := hOutputZero
      phase29_head_not_seven := hNotSeven
      phase29_head_cases := hSourceCases
      following31_head_cases := hFollowingCases }

end B581Row107U9SevenDHeadNineFollowingScanPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDHeadNineFollowingScanPhysical.closing_b581_row107_u9_seven_d_head_nine_following_scan_physical

import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q9TwoOneCut
import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q9ThreeSourceFive
import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11SurvivorSameWord
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineElevenSameWordPredecessor

/-! The fixed Q9 [...,2,1] restrictions on the SAME whole Q/B/n.
Cut10 is independent of n. The full earlier endpoint and phase14/16/18
record is returned unchanged. No Q9 coverage premise is manufactured.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseNineElevenSameWordPredecessor ClosingOpeningSameWordPredecessor
open PhaseThirteenCommonSixTerminalCut PhaseSixteenEighteenB581ForwardSources
open B581Row107Q11SurvivorNext B581Row107Q11SurvivorSameWord
open B581Row107Q9TwoOneCut B581Row107Q9ThreeSourceFive
open B581Row107PhaseTwelveOneHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q9TwoOneSameWord

structure B581Row107Q9TwoOneData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : B581Row107Q11SurvivorData Q B
  q9_prefix : (Q 9).take 10=q9TwoOnePrefix
  q11_prefix : (Q 11).take 10=q11SurvivorSix
  source_bounded : bounded ((Q 9).drop 10)
  image_bounded : bounded
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 9).drop 10) 0 1)
  source_reverse : exitCarry ((Q 9).drop 10).reverse 1=0
  source_terminal_zero : Terminal16State ((Q 9).drop 10++[16,16]) 0
  phase10_residual :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned ((Q 9).drop 10) 0 1)
      0 1 (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned ((Q 9).drop 10) 0 1).reverse 1) 4=
      (Q 11).drop 10++[10]
  three_five :
    ∀ U : List Nat, (Q 11).drop 10=3::U →
      ∃ V, (Q 9).drop 10=5::V ∧ Terminal16State (V++[16,16]) 5 ∧
        AlignedPaddedState V (U++[10]) 0 1 1 1 4 0
  three_tail_not_one :
    ∀ U : List Nat, (Q 11).drop 10=3::U → U.headD 0≠1

theorem closing_b581_row107_q9_two_one_refinement
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9TwoOnePrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorSix) :
    ClosingOpeningWholeState Q B n ∧ B581Row107Q9TwoOneData Q B := by
  have hData := (closing_b581_row107_survivor_next Q B n hWhole hB9 hC10).2
  have hNine : PhaseNineElevenPredecessorPrefix Q B n := hWhole.1.1.1.1.1.1
  rcases hNine with
    ⟨hEarlier,_,hQ9,_,hQ10,_,_,_,hFull,hTerminal,_,_,_,_,_,_,_⟩
  have hQ10Bound : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) := by
    simpa only [hQ10] using hEarlier.1.2.1
  let H := (Q 9).drop 10
  let K := (Q 11).drop 10
  let R := ((Q 13).drop 10).tail
  have hQ9Split : Q 9=q9TwoOnePrefix++H := by
    dsimp only [H]
    rw [←hQ9Ten,List.take_append_drop]
  have hQ11Split : Q 11=q11SurvivorSix++K := by
    dsimp only [K]
    rw [←hQ11Ten,List.take_append_drop]
  have hH : bounded H := fun z hz => hQ9 z
    (by rw [hQ9Split]; exact List.mem_append_right _ hz)
  have hForward : exitCarry q9TwoOnePrefix 1=0 := by rfl
  have hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned H 0 1) := by
    intro z hz
    apply hQ10Bound z
    rw [hQ9Split,aligned_append,hForward]
    exact List.mem_append_right _ hz
  have hFixedState : Terminal16State ((q9TwoOnePrefix++H)++[16,16]) 8 := by
    exact Eq.mp
      (congrArg (fun X : List Nat => Terminal16State (X++[16,16]) 8) hQ9Split)
      hTerminal
  have hFixedMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (q9TwoOnePrefix++H) 1 1)
      0 1 (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned
          (q9TwoOnePrefix++H) 1 1).reverse 1) 4=
      (q11SurvivorSix++K)++[10] := by
    let f := fun X : List Nat =>
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 1
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4
    have hSource : f (q9TwoOnePrefix++H)=Q 11++[10] :=
      Eq.mp (congrArg (fun X : List Nat => f X=Q 11++[10]) hQ9Split) hFull
    exact hSource.trans (congrArg (fun X : List Nat => X++[10]) hQ11Split)
  obtain ⟨hHReverse,hHState,hMap⟩ :=
    q9_two_one_complete_cut H K hH hImage hFixedState hFixedMap
  have hR : bounded R := fun z hz => hData.earlier.source_suffix_bounded z
    (by rw [hData.earlier.source_nine]; exact List.mem_cons_of_mem 9 hz)
  have hRImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 0) := by
    intro z hz
    apply hData.earlier.image_suffix_bounded z
    rw [hData.earlier.source_image_nine]
    exact List.mem_cons_of_mem 9 hz
  have hThree :
      ∀ U : List Nat, K=3::U →
        Terminal16State (U++[10,13]) 1 ∧
          AlignedPaddedState U (R++[4]) 0 1 0 6 2 0 := by
    intro U hK
    rcases hData.six_next hQ11Ten with hFirst | hSecond
    · obtain ⟨T,hWord,hT,hTMap⟩ := hFirst
      have hTail : U=T := (List.cons.inj (hK.symm.trans hWord)).2
      rw [hTail]
      exact ⟨hT,hTMap⟩
    · obtain ⟨T,hWord,hT,hTMap⟩ := hSecond
      have hBad : (3:Nat)=7 := (List.cons.inj (hK.symm.trans hWord)).1
      omega
  have hThreeFive :
      ∀ U : List Nat, K=3::U →
        ∃ V, H=5::V ∧ Terminal16State (V++[16,16]) 5 ∧
          AlignedPaddedState V (U++[10]) 0 1 1 1 4 0 := by
    intro U hK
    obtain ⟨hU,hUMap⟩ := hThree U hK
    exact q9_state_zero_target_three_source_five H U R hH hImage
      hHState hHReverse (by simpa only [hK] using hMap) hU hUMap
      hR hRImage hData.earlier.source_terminal_six
      hData.earlier.source_tail_reverse hData.earlier.image_tail_reverse
  have hTailNotOne :
      ∀ U : List Nat, K=3::U → U.headD 0≠1 := by
    intro U hK hOne
    obtain ⟨hU,hUMap⟩ := hThree U hK
    cases U with
    | nil =>
      change (0:Nat)=1 at hOne
      omega
    | cons u D =>
      have hu : u=1 := by simpa only [List.headD_cons] using hOne
      exact phase12_source_one_row107_impossible D R
        (by simpa only [hu] using hU)
        (by simpa only [hu] using hUMap)
        hR hRImage hData.earlier.source_terminal_six
        hData.earlier.source_tail_reverse hData.earlier.image_tail_reverse
  exact ⟨hWhole,{
    earlier := hData
    q9_prefix := hQ9Ten
    q11_prefix := hQ11Ten
    source_bounded := hH
    image_bounded := hImage
    source_reverse := hHReverse
    source_terminal_zero := hHState
    phase10_residual := hMap
    three_five := hThreeFive
    three_tail_not_one := hTailNotOne }⟩

end B581Row107Q9TwoOneSameWord
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107Q9TwoOneSameWord.closing_b581_row107_q9_two_one_refinement

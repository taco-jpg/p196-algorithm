import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroPhaseSixSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroSixCut
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveSmallHead

/-! The H0/U6 raw cuts are applied only to the original SAME words.
The original phase12 ports force the retained U6 tail reverse carry0.
All five caller guards and the U4/U9 alternatives remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581PhaseSixC6TwelveElevenNineCut
open B581Row107ZeroPhaseSixSameWord B581Row107ZeroSixCut
open B581Row107PhaseTwelveSmallHead B581Row107PhaseTwelveSmallHeadScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroSixSameWord

structure ZeroSixData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroPhaseSixData Q B
  coupled : ∃ S F C D V Z : List Nat, ∃ y s k : Nat,
    Q 7=8::S ∧
    S++[4]=phase8FourThirteenSourcePrefix++(4::10::F) ∧
    (Q 9).drop 10=0::2::C ∧
    (Q 11).drop 10=7::6::D ∧
    Q 5=[7,12,7,5,3,10,9,12,11,17,10,10]++(y::Z) ∧
    Q 3=[12,12,10,6,4,10,8,11]++V ∧
    C6TwelveElevenNineData V (11::17::10::10::y::Z) ((Q 7).drop 11) ∧
    ((y=13 ∧ s=1 ∧ k=0) ∨ (y=18 ∧ s=0 ∧ k=1)) ∧
    Terminal16State (Z++[10,13]) (y-9) ∧
    AlignedPaddedState Z F 1 1 0 8 2 s ∧
    paddedScan (aligned Z 1 1) k 0
      (8-k+exitCarry (aligned Z 1 1).reverse 0) 2=F ∧
    Terminal16State (F++[10]) 8 ∧
    AlignedPaddedState F (C++[16]) 1 0 0 1 8 1 ∧
    paddedScan (aligned F 1 0) 0 0
      (1+exitCarry (aligned F 1 0).reverse 0) 8=C++[16] ∧
    Terminal16State (C++[16,16]) 1 ∧
    AlignedPaddedState C (D++[10]) 0 1 1 5 4 1 ∧
    paddedScan (aligned C 0 1) 0 1
      (5+exitCarry (aligned C 0 1).reverse 1) 4=D++[10] ∧
    Terminal16State (D++[10,13]) 5 ∧
    exitCarry D.reverse 1=0 ∧
    AlignedPaddedState (6::D) (((Q 13).drop 10).tail++[4]) 0 1 0 6 2 0 ∧
    (((Q 13).drop 10).tail).headD 0=9

theorem closing_b581_row107_zero_six_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ((∃ U : List Nat, (Q 11).drop 10=7::U ∧
        (U.headD 0=4 ∨ U.headD 0=9)) ∨ ZeroSixData Q B) := by
  have hJoined := closing_b581_row107_zero_phase_six_data
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hBase := hJoined.2
  obtain ⟨S,T,A,U,Y,V,hSeven,hSource,hExtended,hQ9,hQ11,hQ5,hQ3,hC6,
      hYState,hYMap,hYScan,hTState,hTMap,hTScan,hAState,hAMap,hAScan,
      hUState,hUMap,hUHeads,hTHeads⟩ := hBase.coupled
  rcases hUHeads with hUFour | hUSix | hUNine
  · exact ⟨hWhole,hBase,Or.inl ⟨U,hQ11,Or.inl hUFour⟩⟩
  · cases U with
    | nil =>
      change (0 : Nat)=6 at hUSix
      omega
    | cons u D =>
      have huSix : u=6 := by simpa only [List.headD_cons] using hUSix
      have hSixState : Terminal16State ((6::D)++[10,13]) 1 := by
        simpa only [huSix] using hUState
      let R := ((Q 13).drop 10).tail
      have hSixMap : AlignedPaddedState (6::D) (R++[4]) 0 1 0 6 2 0 := by
        simpa only [huSix] using hUMap
      have hOriginal := hBase.earlier.earlier.earlier
      have hR : bounded R := by
        intro z hz
        apply hOriginal.source_suffix_bounded z
        rw [hOriginal.source_nine]
        exact List.mem_cons_of_mem 9 hz
      have hRImage : bounded (aligned R 0 0) := by
        intro z hz
        apply hOriginal.image_suffix_bounded z
        rw [hOriginal.source_image_nine]
        exact List.mem_cons_of_mem 9 hz
      obtain ⟨x,E,hUShape,hSmallCases⟩ :=
        complete_phase12_state_one_head_cases (6::D) R hSixState hSixMap
          hR hRImage hOriginal.source_terminal_six
          hOriginal.source_tail_reverse hOriginal.image_tail_reverse
      have hx : x=6 := (List.cons.inj hUShape).1.symm
      have hE : E=D := (List.cons.inj hUShape).2.symm
      have hHeadCases : PhaseTwelveSurvivingHeadCase 6
          (exitCarry D.reverse 1) (R.headD 0) := by
        simpa only [hx,hE] using hSmallCases
      have hDPort : exitCarry D.reverse 1=0 ∧ R.headD 0=9 := by
        unfold PhaseTwelveSurvivingHeadCase at hHeadCases
        rcases hHeadCases with ⟨hFour,_⟩ | ⟨_,hReverse,hHead⟩ |
          ⟨hEight,_⟩ | ⟨hNine,_⟩
        · omega
        · exact ⟨hReverse,hHead⟩
        · omega
        · omega
      have hDState : Terminal16State (D++[10,13]) 5 :=
        terminal16_normal_step (D++[10,13]) 1 6
          (by simpa only [List.cons_append] using hSixState)
          (by decide) (by decide)
      obtain ⟨F,C,hTTen,hATwo,hFState,hFMap,hFScan,hCState,hCMap,hCScan⟩ :=
        phase8_phase10_zero_six_complete_cut T A D
          hTState hTMap hTScan hAState
          (by simpa only [huSix,List.cons_append] using hAMap)
          (by simpa only [huSix,List.cons_append] using hAScan)
      have hFNe : F≠[] := by
        intro hNil
        have hBad : (0 : Nat)=1 := by
          simpa only [hNil,List.reverse_nil,exitCarry] using hFMap.source_reverse
        omega
      obtain ⟨y,Z,s,k,hYWord,hYCases,hZState,hZMap,hZScan⟩ :=
        phase6_terminal_nine_target_ten_complete_cut Y F hFNe hYState
          (by simpa only [hTTen] using hYMap)
          (by simpa only [hTTen] using hYScan)
      have hQ5Final : Q 5=[7,12,7,5,3,10,9,12,11,17,10,10]++(y::Z) := by
        simpa only [hYWord] using hQ5
      have hC6Final : C6TwelveElevenNineData V
          (11::17::10::10::y::Z) ((Q 7).drop 11) := by
        simpa only [hYWord] using hC6
      refine ⟨hWhole,hBase,Or.inr { earlier := hBase, coupled := ?_ }⟩
      exact ⟨S,F,C,D,V,Z,y,s,k,hSeven,
        by simpa only [hTTen] using hSource,
        by simpa only [hATwo] using hQ9,
        by simpa only [huSix] using hQ11,
        hQ5Final,hQ3,hC6Final,hYCases,hZState,hZMap,hZScan,
        hFState,hFMap,hFScan,hCState,hCMap,hCScan,hDState,hDPort.1,
        hSixMap,hDPort.2⟩
  · exact ⟨hWhole,hBase,Or.inl ⟨U,hQ11,Or.inr hUNine⟩⟩

#print axioms closing_b581_row107_zero_six_cases
end B581Row107ZeroSixSameWord
end UniformCapLeftTailDynamics

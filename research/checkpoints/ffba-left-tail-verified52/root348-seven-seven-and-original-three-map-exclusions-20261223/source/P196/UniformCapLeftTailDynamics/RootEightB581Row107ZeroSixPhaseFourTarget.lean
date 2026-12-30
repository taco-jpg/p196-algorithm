import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroSixSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroSixSecondCut
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveSixHeadTransport

/-! Reuse the existing phase12 source6 transport on the original SAME
row107 words. Its forced following7 joins the new phase8/10 cuts to
the original earlier phase6 word. No additional caller premise is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581PhaseSixC6TwelveElevenNineCut
open B581Row107ZeroPhaseSixSameWord B581Row107ZeroSixSameWord
open B581Row107ZeroSixSecondCut B581Row107PhaseTwelveSixHeadTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroSixPhaseFourTarget

theorem zero_six_same_word_phase4_target
    (Q : Nat → List Nat) (B : List Nat) (hSix : ZeroSixData Q B) :
    ∃ V Z : List Nat,
      Q 5=[7,12,7,5,3,10,9,12,11,17,10,10,13,12]++Z ∧
      Q 3=[12,12,10,6,4,10,8,11]++V ∧
      C6TwelveElevenNineData V (11::17::10::10::13::12::Z) ((Q 7).drop 11) := by
  obtain ⟨S,F,C,D,V,X,y,s,k,hSeven,hSource,hQ9,hQ11,hQ5,hQ3,hC6,
      hYCases,hXState,hXMap,hXScan,hFState,hFMap,hFScan,
      hCState,hCMap,hCScan,hDState,hDReverse,hUMap,hRHead⟩ := hSix.coupled
  have hBase := hSix.earlier
  obtain ⟨S0,T0,A0,U0,Y0,V0,hOldSeven,hOldSource,hOldExtended,hOldQ9,
      hOldQ11,hOldQ5,hOldQ3,hOldC6,hYState,hYMap,hYScan,
      hOldTState,hOldTMap,hOldTScan,hOldAState,hOldAMap,hOldAScan,
      hOldUState,hOldUMap,hOldUHeads,hOldTHeads⟩ := hBase.coupled
  have hUIdentity : U0=6::D :=
    (List.cons.inj (hOldQ11.symm.trans hQ11)).2
  have hSixState : Terminal16State ((6::D)++[10,13]) 1 := by
    simpa only [hUIdentity] using hOldUState
  let R := ((Q 13).drop 10).tail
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
  obtain ⟨J,hDWord,hJState,hJMap⟩ :=
    phase12_source_six_row107_transport D R hSixState hUMap
      hR hRImage hOriginal.source_terminal_six
      hOriginal.source_tail_reverse hOriginal.image_tail_reverse
  obtain ⟨G,E,hFWord,hCWord,hGState,hG,hGImage,hGReverse,hGImageReverse,
      hGScan,hCLiteral,hEMap,hEScan⟩ :=
    phase8_phase10_zero_six_second_cut F C J hFState hFMap hCState
      (by simpa only [hDWord,List.cons_append] using hCMap)
      (by simpa only [hDWord,List.cons_append] using hCScan)
  have hGNe : G≠[] := by
    intro hNil
    have hEmpty : aligned G 1 0=[] := by
      rw [hNil]
      rfl
    have hBad : (0 : Nat)=1 := by
      simpa only [hEmpty,List.reverse_nil,exitCarry] using hGImageReverse
    omega
  have hSIdentity : S0=S :=
    (List.cons.inj (hOldSeven.symm.trans hSeven)).2
  have hSourceIdentity :
      phase8FourThirteenSourcePrefix++(4::T0)=
        phase8FourThirteenSourcePrefix++(4::10::F) := by
    calc
      phase8FourThirteenSourcePrefix++(4::T0)=S0++[4] := hOldSource.symm
      _ =S++[4] := congrArg (fun W : List Nat => W++[4]) hSIdentity
      _ =phase8FourThirteenSourcePrefix++(4::10::F) := hSource
  have hTIdentity : T0=10::F := by
    have hh := congrArg (fun W : List Nat => W.drop 11) hSourceIdentity
    simpa only [phase8FourThirteenSourcePrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh
  obtain ⟨Z,hYWord,hZState,hZMap,hZScan⟩ :=
    phase6_terminal_nine_ten_fourteen_complete_cut Y0 G hGNe hYState
      (by simpa only [hTIdentity,hFWord] using hYMap)
      (by simpa only [hTIdentity,hFWord] using hYScan)
  have hQ5Final : Q 5=[7,12,7,5,3,10,9,12,11,17,10,10,13,12]++Z := by
    simpa only [hYWord,List.cons_append,List.nil_append] using hOldQ5
  have hC6Final :
      C6TwelveElevenNineData V0 (11::17::10::10::13::12::Z) ((Q 7).drop 11) := by
    simpa only [hYWord] using hOldC6
  exact ⟨V0,Z,hQ5Final,hOldQ3,hC6Final⟩

#print axioms zero_six_same_word_phase4_target
end B581Row107ZeroSixPhaseFourTarget
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroTerminalTails
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalEndpointRestriction

/-! Attach the new zero-source residual transport to the SAME closing parent.
The original parameter n, original ReturningLeftCap, phase29 entrance,
complete original endpoint cover, and both raw3/raw26 alternatives remain.
The new cuts are independently10 for Q11/Q13 and9 for B/Q17.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates CarryAnnotatedPrefixInverse
open PhaseElevenThirteenSameWordPredecessor
open PhaseElevenThirteenCarryAnnotatedPredecessor
open PhaseTwelveFourteenSameWordTerminalState
open PhaseElevenThirteenEndpointCompatibility
open PhaseThirteenFifteenEndpointCompatibility
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11PositiveResidualSources B537OriginalEndpointRestriction
open B537Q11ZeroResidualSources B537Q11ZeroResidualTransport B537Q11ZeroTerminalTails
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q11ZeroOriginalTransport

private theorem b537_zero_original_row_data
    (row : EndpointRow)
    (hRow : row=b537Q11ZeroFirstRow ∨ row=b537Q11ZeroSecondRow) :
    row.2.1=0 ∧ row.2.2=1 ∧ row.1.length=10 ∧
      exitCarry row.1 1=1 ∧ phaseElevenRowInlet row=0 ∧ phaseElevenRowPad row=0 := by
  rcases hRow with rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

structure B537ZeroOriginalResidualData (Q : Nat → List Nat) (B : List Nat) : Prop where
  source_bounded : bounded ((Q 11).drop 10)
  q13_bounded : bounded ((Q 13).drop 10)
  b_bounded : bounded (B.drop 9)
  phase12_image_bounded : bounded
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 11).drop 10) 1 1)
  phase14_image_bounded : bounded
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 13).drop 10) 1 0)
  phase16_image_bounded : bounded
    (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1)
  q11_source_port : exitCarry ((Q 11).drop 10).reverse 1=0
  phase12_image_port : exitCarry
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 11).drop 10) 1 1).reverse 0=1
  q13_source_port : exitCarry ((Q 13).drop 10).reverse 0=0
  phase14_image_port : exitCarry
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 13).drop 10) 1 0).reverse 0=1
  b_source_port : exitCarry (B.drop 9).reverse 1=0
  q17_source_port : exitCarry ((Q 17).drop 9).reverse 1=0
  phase12_complete : paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 11).drop 10) 1 1) 0 0 0 2=
      (Q 13).drop 10++[4]
  phase14_complete : paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 13).drop 10) 1 0) 0 0 0 8=
      B.drop 9++[16]
  phase16_complete : paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1) 0 1
    (5+exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1) 4=
      (Q 17).drop 9
  original_row_terminal :
    (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow ∧
      Terminal16State ((Q 11).drop 10++[10,13]) 7) ∨
    (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroSecondRow ∧
      Terminal16State ((Q 11).drop 10++[10,13]) 4)
  heads : B537ZeroResidualHeads ((Q 11).drop 10) ((Q 13).drop 10)
    (B.drop 9) ((Q 17).drop 9)
  tail_maps : B537ZeroResidualTailMaps ((Q 11).drop 10) ((Q 13).drop 10)
    (B.drop 9) ((Q 17).drop 9)
  tail_terminal : B537ZeroTransportedTerminalStates ((Q 13).drop 10)
    (B.drop 9) ((Q 17).drop 9)

theorem closing_b537_original_zero_three_map_transport
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B := by
  have hOldResult := closing_b537_original_two_source_zero_rows Q h B n R29 hWhole h29 hB9
  have hEntrance := hOldResult.2.1
  have hCoverage := hOldResult.2.2.1
  have hRows := hOldResult.2.2.2
  have hFacts := b537_zero_original_row_data (PhaseElevenSourceEndpoint Q 10) hRows
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hTenData := hEleven.1
  rcases hTenData with
    ⟨hEarlier,hQ10,hQ11,hMap10,hForward11,hReverse11,hRow12,
      hTerminal11,hWhole11,hLength11,hLength12⟩
  have hState : PhaseTwelveFourteenSameWordState Q B := hEleven.1.1
  have hStateData := hState
  rcases hStateData with
    ⟨hTrace,hQ12,hQ13,hQ14,hRow14,hForward13,hReverse13,hMap12,
      hTerminal13,hWhole13,hMap14,hQ15,hBTerminal,
      hLength13,hLength14,hLengthB⟩
  let R := (Q 11).drop 10
  let C := (Q 13).drop 10
  let T := B.drop 9
  let E := (Q 17).drop 9
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  let K := N152CarrySeparation.NeutralRunInverse.aligned C 1 0
  let J := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hRr : exitCarry R.reverse 1=0 := hFacts.1
  have hTakeLength : ((Q 11).take 10).length=10 := hFacts.2.2.1
  have hDSize : 10≤(Q 11).length := by
    calc
      10=((Q 11).take 10).length := hTakeLength.symm
      _≤(Q 11).length := List.length_take_le' 10 (Q 11)
  have hDForward : exitCarry ((Q 11).take 10) 1=1 := hFacts.2.2.2.1
  have hDInlet : phaseElevenRowInlet (PhaseElevenSourceEndpoint Q 10)=0 :=
    hFacts.2.2.2.2.1
  have hDPad : phaseElevenRowPad (PhaseElevenSourceEndpoint Q 10)=0 :=
    hFacts.2.2.2.2.2
  have hData11 := (phase11_phase13_endpoint_compatibility Q B n 10 hEleven hDSize).2
  have hCSize : 10≤(Q 13).length := hData11.target_length
  have hQ11Split : Q 11=(Q 11).take 10++R := (List.take_append_drop 10 (Q 11)).symm
  have hQ12Split :
      Q 12=N152CarrySeparation.NeutralRunInverse.aligned ((Q 11).take 10) 1 0++H := by
    calc
      Q 12=N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1 := hRow12
      _=N152CarrySeparation.NeutralRunInverse.aligned ((Q 11).take 10++R) 1 1 :=
        congrArg (fun L : List Nat =>
          N152CarrySeparation.NeutralRunInverse.aligned L 1 1) hQ11Split
      _=N152CarrySeparation.NeutralRunInverse.aligned ((Q 11).take 10) 1 0++H := by
        rw [aligned_append,hRr,hDForward]
  have hPrefixImageLength :
      (N152CarrySeparation.NeutralRunInverse.aligned ((Q 11).take 10) 1 0).length=10 := by
    rw [PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
    exact hTakeLength
  have hQ12Drop : (Q 12).drop 10=H := by
    rw [hQ12Split]
    exact List.drop_left' hPrefixImageLength
  have hHr : exitCarry H.reverse 0=1 := by
    have he := hData11.image_endpoint
    rw [hFacts.2.1,hQ12Drop] at he
    exact he.symm
  have hCrow : PhaseThirteenTargetEndpoint Q 10=b537Q13FirstRow :=
    hCoverage.2.2.2.1
  have hCWord : (Q 13).take 10=b537Q13FirstPrefix :=
    congrArg (fun row : EndpointRow => row.1) hCrow
  have hCr : exitCarry C.reverse 0=0 :=
    congrArg (fun row : EndpointRow => row.2.1) hCrow
  have hCSplit : Q 13=b537Q13FirstPrefix++C := by
    simpa only [C,hCWord] using (List.take_append_drop 10 (Q 13)).symm
  obtain ⟨_,_,hCAlign,hCForward,_,_,hCInlet,hCPad⟩ :=
    b537_fixed_original_row_data
  have hQ14Split : Q 14=b537Q13FirstImage++K := by
    rw [hRow14,hCSplit,aligned_append,hCr,hCForward,hCAlign]
  have hQ14Drop : (Q 14).drop 10=K := by
    rw [hQ14Split]
    exact List.drop_left' (by rfl)
  have hData15 := (phase13_seeded_phase15_endpoint_compatibility Q B 10 hState hCSize).2
  have hKr : exitCarry K.reverse 0=1 := by
    have he := hData15.image_endpoint
    rw [hCrow,hQ14Drop] at he
    exact he.symm
  have h12Cut : paddedScan H 0 0 0 2=C++[4] := by
    simpa only [hDInlet,hDPad,hQ12Drop,C] using hData11.complete_residual
  have h14Cut : paddedScan K 0 0 0 8=T++[16] := by
    simpa only [hCrow,hCInlet,hCPad,hQ14Drop,List.drop_succ_cons,T]
      using hData15.complete_residual
  have hEntranceData := hEntrance
  rcases hEntranceData with ⟨hLate,hSameTrace,hTr,hEWord,hEr,hSWord⟩
  have hSixteen := hSameTrace.2.1
  rcases hSixteen with ⟨hB,_,_,_,_,hImage16,_,h17,_,_,_,_,_,_,_⟩
  have h16Raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=
      Q 17 := by
    simpa only [phase16Prefix,paddedScan] using h17.symm
  have hBSplit : B=b537Prefix++T := by
    simpa only [T,hB9] using (List.take_append_drop 9 B).symm
  have h16Image : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++T) 1 1) := by
    rw [←hBSplit]
    exact hImage16
  have h16Map : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++T) 1 1) 0 1
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++T) 1 1).reverse 1) 4=
      Q 17 := by
    simpa only [←hBSplit] using h16Raw
  have h16Cut := b537_phase16_residual T (Q 17) hTr h16Image h16Map
  have hJSplit :
      N152CarrySeparation.NeutralRunInverse.aligned B 1 1=b537DImage++J := by
    rw [hBSplit,aligned_append,hTr]
    rfl
  have hRBound : bounded R := by
    intro x hx
    apply hQ11 x
    rw [hQ11Split]
    exact List.mem_append.mpr (Or.inr hx)
  have hCBound : bounded C := by
    intro x hx
    apply hQ13 x
    rw [hCSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hTBound : bounded T := by
    intro x hx
    apply hB x
    rw [hBSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hHBound : bounded H := by
    intro x hx
    apply hQ12 x
    rw [hQ12Split]
    exact List.mem_append.mpr (Or.inr hx)
  have hKBound : bounded K := by
    intro x hx
    apply hQ14 x
    rw [hQ14Split]
    exact List.mem_append.mpr (Or.inr hx)
  have hJBound : bounded J := by
    intro x hx
    apply hImage16 x
    rw [hJSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hTerminalRows :
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow ∧
        Terminal16State (R++[10,13]) 7) ∨
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroSecondRow ∧
        Terminal16State (R++[10,13]) 4) := by
    rcases hRows with hFirst | hSecond
    · refine Or.inl ⟨hFirst,?_⟩
      have hPrefix : (Q 11).take 10=b537Q11ZeroFirstPrefix :=
        congrArg (fun row : EndpointRow => row.1) hFirst
      have hSplit : Q 11=b537Q11ZeroFirstPrefix++R := by
        simpa only [hPrefix] using hQ11Split
      exact b537_q11_zero_first_terminal_tail R
        (by rw [←hSplit]; exact hTerminal11)
    · refine Or.inr ⟨hSecond,?_⟩
      have hPrefix : (Q 11).take 10=b537Q11ZeroSecondPrefix :=
        congrArg (fun row : EndpointRow => row.1) hSecond
      have hSplit : Q 11=b537Q11ZeroSecondPrefix++R := by
        simpa only [hPrefix] using hQ11Split
      exact b537_q11_zero_second_terminal_tail R
        (by rw [←hSplit]; exact hTerminal11)
  have hHeads := b537_zero_three_map_heads R C T E
    hRBound hCBound hTBound hHBound hKBound hJBound
    hRr hHr hCr hKr hTr hEr h12Cut h14Cut h16Cut
  have hTailMaps := (b537_zero_three_map_tail_transport R C T E
    hRBound hCBound hTBound hHBound hKBound hJBound
    hHr hKr hTr h12Cut h14Cut h16Cut hHeads).2
  have hTailStates := (b537_zero_tail_maps_terminal_states R C T E hTailMaps).2
  refine ⟨hWhole,hEntrance,hCoverage,?_⟩
  exact
    { source_bounded := hRBound
      q13_bounded := hCBound
      b_bounded := hTBound
      phase12_image_bounded := hHBound
      phase14_image_bounded := hKBound
      phase16_image_bounded := hJBound
      q11_source_port := hRr
      phase12_image_port := hHr
      q13_source_port := hCr
      phase14_image_port := hKr
      b_source_port := hTr
      q17_source_port := hEr
      phase12_complete := h12Cut
      phase14_complete := h14Cut
      phase16_complete := h16Cut
      original_row_terminal := hTerminalRows
      heads := hHeads
      tail_maps := hTailMaps
      tail_terminal := hTailStates }

#print axioms b537_zero_original_row_data
#print axioms closing_b537_original_zero_three_map_transport
end B537Q11ZeroOriginalTransport
end UniformCapLeftTailDynamics

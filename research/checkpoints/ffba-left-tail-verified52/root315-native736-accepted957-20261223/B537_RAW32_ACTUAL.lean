import P196.UniformCapLeftTailDynamics.RootEightB537Q11PositiveResidualSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenB537OriginalHighThreeEntrance

/-! Exclude the exact original Q11 source-one occurrence under B537.
The Q13 prefix and both of its residual ports are derived from the
complete phase12/14 maps; they are not assumed from a marginal table.
The original whole parent and original high-three entrance remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open CarryAnnotatedPrefixInverse
open PhaseElevenThirteenSameWordPredecessor
open PhaseElevenThirteenCarryAnnotatedPredecessor
open PhaseTwelveFourteenSameWordTerminalState
open PhaseElevenThirteenEndpointCompatibility
open PhaseThirteenFifteenEndpointCompatibility
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11PositiveResidualSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q11PositiveOriginalExclusion

theorem closing_b537_q11_positive_original_row_exclusion
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R)
    (hB9 : B.take 9=b537Prefix) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R ∧
      PhaseElevenSourceEndpoint Q 10≠b537Q11OneRow := by
  have hEntrance := (closing_b537_original_phase24_entrance
    Q h B n R hWhole h29 hB9).2
  refine ⟨hWhole,hEntrance,?_⟩
  intro hDrow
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
  let R11 := (Q 11).drop 10
  let C13 := (Q 13).drop 10
  let T15 := B.drop 9
  let E17 := (Q 17).drop 9
  let H12 := N152CarrySeparation.NeutralRunInverse.aligned R11 0 1
  let H14 := N152CarrySeparation.NeutralRunInverse.aligned C13 1 0
  obtain ⟨hDAlign,hDForward,hCAlign,hCForward,hDInlet,hDPad,hCInlet,hCPad⟩ :=
    b537_fixed_original_row_data
  have hDWord : (Q 11).take 10=b537Q11OnePrefix := by
    have hp := congrArg (fun row : EndpointRow => row.1) hDrow
    simpa only [PhaseElevenSourceEndpoint,b537Q11OneRow] using hp
  have hDr : exitCarry R11.reverse 1=1 := by
    have hp := congrArg (fun row : EndpointRow => row.2.1) hDrow
    simpa only [PhaseElevenSourceEndpoint,b537Q11OneRow,R11] using hp
  have hDSize : 10<=(Q 11).length := by
    have ht : ((Q 11).take 10).length=10 := by rw [hDWord]; rfl
    rw [←ht]
    exact List.length_take_le' 10 (Q 11)
  have hData11 := (phase11_phase13_endpoint_compatibility Q B n 10 hEleven hDSize).2
  have hCSize : 10<=(Q 13).length := hData11.target_length
  have hQ12r : exitCarry ((Q 12).drop 10).reverse 0=1 := by
    have hp := hData11.image_endpoint
    rw [hDrow] at hp
    exact hp.symm
  have hSmall :
      phaseElevenRowPad (PhaseElevenSourceEndpoint Q 10)+
        phaseElevenRowInlet (PhaseElevenSourceEndpoint Q 10)<
          (PhaseElevenSourceEndpoint Q 10).2.2 := by
    rw [hDrow,hDPad,hDInlet]
    decide
  have hCr : exitCarry C13.reverse 0=0 := by
    have hp := hData11.compatible.1 hSmall
    simpa only [PhaseThirteenTargetEndpoint,C13] using hp
  have hDSplit : Q 11=b537Q11OnePrefix++R11 := by
    simpa only [R11,hDWord] using (List.take_append_drop 10 (Q 11)).symm
  have hQ12Split : Q 12=b537Q11OneImage++H12 := by
    rw [hRow12,hDSplit,aligned_append,hDr,hDForward,hDAlign]
  have hQ12Drop : (Q 12).drop 10=H12 := by
    rw [hQ12Split]
    exact List.drop_left' (by rfl)
  have hHr : exitCarry H12.reverse 0=1 := by
    rw [←hQ12Drop]
    exact hQ12r
  have hAnnotated := phase11_phase13_carry_annotated_prefix Q B n hEleven
  have hWhole12 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1) 0 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).reverse 0) 2=
        Q 13++[4] := hAnnotated.2.2.2.2.2.2.1
  have hWhole12Split :
      paddedScan (b537Q11OneImage++H12) 0 0
        (2+exitCarry (b537Q11OneImage++H12).reverse 0) 2=Q 13++[4] := by
    have hPhysical : paddedScan (Q 12) 0 0
        (2+exitCarry (Q 12).reverse 0) 2=Q 13++[4] := by
      simpa only [←hRow12] using hWhole12
    simpa only [hQ12Split] using hPhysical
  have hCWord := b537_one_phase12_prefix H12 hHr
  rw [hWhole12Split,List.take_append_of_le_length hCSize] at hCWord
  have hCSplit : Q 13=b537Q13FirstPrefix++C13 := by
    simpa only [C13,hCWord] using (List.take_append_drop 10 (Q 13)).symm
  have hQ14Split : Q 14=b537Q13FirstImage++H14 := by
    rw [hRow14,hCSplit,aligned_append,hCr,hCForward,hCAlign]
  have hQ14Drop : (Q 14).drop 10=H14 := by
    rw [hQ14Split]
    exact List.drop_left' (by rfl)
  have hH14Bound : bounded H14 := by
    intro x hx
    apply hQ14 x
    rw [hQ14Split]
    exact List.mem_append.mpr (Or.inr hx)
  have hH14Bit : exitCarry H14.reverse 0<=1 :=
    exit_bound H14.reverse 0 (by decide)
      (fun x hx => hH14Bound x (List.mem_reverse.mp hx))
  have hData15 := (phase13_seeded_phase15_endpoint_compatibility Q B 10 hState hCSize).2
  have hWhole14Split :
      paddedScan (b537Q13FirstImage++H14) 0 0
        (7+exitCarry (b537Q13FirstImage++H14).reverse 0) 8=(11::B)++[16] := by
    simpa only [hQ14Split] using hData15.complete_map
  have hBTarget := b537_one_phase14_prefix H14 hH14Bit
  rw [hWhole14Split,List.take_append_of_le_length hData15.target_length] at hBTarget
  simp only [List.take_succ_cons,hB9] at hBTarget
  have hLast := congrArg (fun L : List Nat => L.drop 9) hBTarget
  have hLastCell : [12]=[11+exitCarry H14.reverse 0] := by
    simpa only [b537Prefix,b537Phase15Ten,List.drop_succ_cons,List.drop_zero] using hLast
  have hLastNat : 11+1=11+exitCarry H14.reverse 0 :=
    (List.cons.inj hLastCell).1
  have hH14r : exitCarry H14.reverse 0=1 :=
    (Nat.add_left_cancel hLastNat).symm
  have hCrow : PhaseThirteenTargetEndpoint Q 10=b537Q13FirstRow := by
    simp only [PhaseThirteenTargetEndpoint,b537Q13FirstRow,
      hCWord,hCr,←hRow14,hQ14Drop,hH14r]
  have h12Cut : paddedScan H12 0 0 0 2=C13++[4] := by
    simpa only [hDrow,hDInlet,hDPad,hQ12Drop,C13] using hData11.complete_residual
  have h14Cut : paddedScan H14 0 0 0 8=T15++[16] := by
    simpa only [hCrow,hCInlet,hCPad,hQ14Drop,List.drop_succ_cons,T15]
      using hData15.complete_residual
  have hEntranceData := hEntrance
  rcases hEntranceData with ⟨hLate,hSameTrace,hBr,hEWord,hEr,hSWord⟩
  have hSixteen := hSameTrace.2.1
  rcases hSixteen with ⟨_,_,_,_,_,hImage16,_,h17,_,_,_,_,_,_,_⟩
  have h16Raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=Q 17 := by
    simpa only [phase16Prefix,paddedScan] using h17.symm
  have hBSplit : B=b537Prefix++T15 := by
    simpa only [T15,hB9] using (List.take_append_drop 9 B).symm
  have h16Image : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++T15) 1 1) := by
    rw [←hBSplit]
    exact hImage16
  have h16Map : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++T15) 1 1) 0 1
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (b537Prefix++T15) 1 1).reverse 1) 4=
      Q 17 := by
    simpa only [←hBSplit] using h16Raw
  have h16Cut := b537_phase16_residual T15 (Q 17) hBr h16Image h16Map
  have hRBound : bounded R11 := by
    intro x hx
    apply hQ11 x
    have hm : x∈(Q 11).take 10++R11 := List.mem_append.mpr (Or.inr hx)
    simpa only [R11,List.take_append_drop] using hm
  have hHBound : bounded H12 := by
    intro x hx
    apply hQ12 x
    rw [hQ12Split]
    exact List.mem_append.mpr (Or.inr hx)
  have hTerminalSplit :
      Terminal16State ((b537Q11OnePrefix++R11)++[10,13]) 6 := by
    rw [←hDSplit]
    exact hTerminal11
  have hRTerminal := b537_q11_one_terminal_tail R11 hTerminalSplit
  exact b537_positive_q11_residual_impossible R11 C13 T15 E17
    hRBound hHBound hRTerminal hDr hHr h12Cut hCr h14Cut hBr h16Cut hEr

theorem closing_b537_q11_positive_original_row_impossible
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R)
    (hB9 : B.take 9=b537Prefix)
    (hDrow : PhaseElevenSourceEndpoint Q 10=b537Q11OneRow) : False := by
  exact (closing_b537_q11_positive_original_row_exclusion
    Q h B n R hWhole h29 hB9).2.2 hDrow

#print axioms closing_b537_q11_positive_original_row_exclusion
#print axioms closing_b537_q11_positive_original_row_impossible
end B537Q11PositiveOriginalExclusion
end UniformCapLeftTailDynamics

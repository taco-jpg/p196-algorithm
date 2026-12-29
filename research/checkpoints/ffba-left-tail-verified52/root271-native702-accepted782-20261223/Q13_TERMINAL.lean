import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelvePrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenFifteenSameTailTerminalState
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The unconditional phase12 edge on the actual full Q12 word.
Its image is Q13++[4], so the existing padded embedding gives the exact
state word Q13++[4,10]. No Q12 last-cell alternative is assumed.
The fixed-B consumer returns the entire original trace first, together
with the same phase14 map and all three equal-length source words.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix PhaseThirtyNinePrefixFilters
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseFourteenFifteenSameTailTerminalState
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwelveFourteenSameWordTerminalState

theorem phase12_full_prefix (X C : List Nat)
    (h : Accept (leftFrame (tableFrame 12) 0 2 4)
      (X++[2,2]) (C++[4,4])) :
    phase12Prefix X=C++[4] := by
  have hX : bounded X := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry X 0≤1 := exit_bound X 0 (by decide) hX
  have hr : exitCarry X.reverse 0≤1 :=
    exit_bound X.reverse 0 (by decide)
      (fun x hx => hX x (List.mem_reverse.mp hx))
  have hcq : (2+exitCarry X 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hcm : (2+exitCarry X 0)%10=2+exitCarry X 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : digits (X++[2,2]) 0=digits X 0++[2+exitCarry X 0,2] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (X++[2,2]).reverse 0).reverse=
      (digits X.reverse 0).reverse++[2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (X++[2,2]).reverse 0=exitCarry X.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 12).lowIn=0 := rfl
  have hH0 : (tableFrame 12).highLeft0=[2] := rfl
  have hH1 : (tableFrame 12).highLeft1=[3] := rfl
  have hR : (tableFrame 12).highRight0=[] := rfl
  have hTL : (tableFrame 12).targetLeft=[] := rfl
  have hTR : (tableFrame 12).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (X++[2,2]).reverse 0=0 then
        (tableFrame 12).highLeft0 else (tableFrame 12).highLeft1)=
      [2+exitCarry X.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry X.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry X.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (X++[2,2]) 0 0 [2]
      [2+exitCarry X.reverse 0] []=C++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits X 0++[2+exitCarry X 0]).length=
      ((2+exitCarry X.reverse 0)::(digits X.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2,2]) (l₂' := [2,2]) hlen
  have hraw : window (X++[2,2]) 0 0 [2]
      [2+exitCarry X.reverse 0] []=phase12Prefix X++[4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase12Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have hcancel : phase12Prefix X++[4,4]=(C++[4])++[4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using hraw.symm.trans hwnd
  exact List.append_cancel_right hcancel

theorem phase12_prefix_terminal16 (X C : List Nat)
    (hX : bounded X) (hMap : phase12Prefix X=C++[4]) :
    Terminal16State (C++[4,10]) 2 ∧
      C++[4,10,16]=phase38Scan (X++[2,8]) 0
        (2+exitCarry X.reverse 0) ∧
      C.length=X.length := by
  have hScan : C++[4]=paddedScan X 0 0 (2+exitCarry X.reverse 0) 2 := by
    simpa only [PhaseTwelvePrefix.phase12Prefix,
      PhaseFourteenThirtySmallOnePrefixInverse.paddedScan] using hMap.symm
  have hState := padded_terminal16_state X (C++[4]) 0 0
    (2+exitCarry X.reverse 0) 2 2 hX (by decide) (by decide)
    (by decide) (by simp only [Nat.add_zero]) hScan
  have hEmbed := phase38_padded_two_tail_embedding X 0 0
    (2+exitCarry X.reverse 0) 2 hX (by decide) (by decide) (by decide)
  have hWhole : C++[4,10,16]=phase38Scan (X++[2,8]) 0
      (2+exitCarry X.reverse 0) := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,←hScan,
      List.append_assoc,List.cons_append,List.nil_append] using hEmbed.symm
  have hLength := congrArg List.length hScan
  rw [padded_scan_length] at hLength
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hLength
  refine ⟨?_,hWhole,?_⟩
  · simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hState
  · exact Nat.add_right_cancel hLength

abbrev PhaseTwelveFourteenSameWordState
    (Q : Nat → List Nat) (B : List Nat) : Prop :=
  PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
    bounded (Q 12) ∧ bounded (Q 13) ∧ bounded (Q 14) ∧
    Q 14=N152CarrySeparation.NeutralRunInverse.aligned (Q 13) 0 0 ∧
    exitCarry (Q 13) 0=0 ∧ exitCarry (Q 13).reverse 0=0 ∧
    phase12Prefix (Q 12)=Q 13++[4] ∧
    Terminal16State (Q 13++[4,10]) 2 ∧
    Q 13++[4,10,16]=phase38Scan (Q 12++[2,8]) 0
      (2+exitCarry (Q 12).reverse 0) ∧
    phase14Prefix (Q 14)=(11::B)++[16] ∧
    Q 15=11::B ∧ Terminal16State B 4 ∧
    (Q 13).length=(Q 12).length ∧
    (Q 14).length=(Q 13).length ∧ B.length+1=(Q 13).length

theorem phase15_trace_phase12_terminal16
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B) :
    PhaseTwelveFourteenSameWordState Q B := by
  have h12 := h 12 (by decide)
  change Accept (leftFrame (tableFrame 12) 0 2 4)
    (Q 12++[2,2]) (Q 13++[4,4]) at h12
  have hX : bounded (Q 12) := fun x hx =>
    h12.1 x (List.mem_append_left _ hx)
  have hC : bounded (Q 13) := by
    have h13 := h 13 (by decide)
    intro x hx
    exact h13.1 x (List.mem_append_left _ hx)
  have hU : bounded (Q 14) := by
    have h14 := h 14 (by decide)
    intro x hx
    exact h14.1 x (List.mem_append_left _ hx)
  have hMap12 := phase12_full_prefix (Q 12) (Q 13) h12
  obtain ⟨hState,hWhole,hLength12⟩ :=
    phase12_prefix_terminal16 (Q 12) (Q 13) hX hMap12
  obtain ⟨hRow14,hForward,hReverse⟩ := returning_phase13_actual_zero_ports Q h
  have hRow15 : Q 15=11::B := hTrace.2.1.2.2.1
  have hMap14 : phase14Prefix (Q 14)=(11::B)++[16] := by
    simpa only [hRow14,hRow15] using hTrace.1.2.2.2.1
  have hStateB : Terminal16State B 4 :=
    (phase15_trace_same_tail_terminal16 Q h B hTrace).2
  have hLength14 : (Q 14).length=(Q 13).length := by
    rw [hRow14,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
  have hScan14 : paddedScan (Q 14) 0 0
      (7+exitCarry (Q 14).reverse 0) 8=(11::B)++[16] := by
    simpa only [PhaseFourteenPrefix.phase14Prefix,
      PhaseFourteenThirtySmallOnePrefixInverse.paddedScan] using hMap14
  have hLengthB0 := congrArg List.length hScan14
  rw [padded_scan_length] at hLengthB0
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hLengthB0
  have hLengthB : B.length+1=(Q 13).length :=
    (Nat.add_right_cancel hLengthB0).symm.trans hLength14
  exact ⟨hTrace,hX,hC,hU,hRow14,hForward,hReverse,hMap12,
    hState,hWhole,hMap14,hRow15,hStateB,hLength12,hLength14,hLengthB⟩

theorem returning_phase12_phase14_same_word
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ B, PhaseTwelveFourteenSameWordState Q B := by
  obtain ⟨B,hTrace⟩ := returning_phase13_actual_fifteen_nineteen_trace Q h
  exact ⟨B,phase15_trace_phase12_terminal16 Q h B hTrace⟩

#print axioms phase12_full_prefix
#print axioms phase12_prefix_terminal16
#print axioms phase15_trace_phase12_terminal16
#print axioms returning_phase12_phase14_same_word
end PhaseTwelveFourteenSameWordTerminalState
end UniformCapLeftTailDynamics

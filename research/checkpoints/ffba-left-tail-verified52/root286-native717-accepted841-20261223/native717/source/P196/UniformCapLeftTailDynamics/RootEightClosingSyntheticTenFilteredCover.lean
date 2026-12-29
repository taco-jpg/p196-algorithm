import P196.UniformCapLeftTailDynamics.RootEightClosingTailFiniteCover

/-! A short actual closing tail has a synthetic ten-cell extension.
The extension is M++[10], not the actual closing word M. Its aligned
image and complete padded map are derived from the actual short parent.
The full terminal relation supplies the exact checker at the synthetic
endpoint. This yields a ten-cell filtered witness in either length case
and removes the nine-cell cover premise from necessary finite rejection.
No physical realization of the synthetic word is asserted.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingTailFiniteCover
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSyntheticTenFilteredCover

abbrev ClosingSyntheticTail (Q : Nat → List Nat) : List Nat :=
  ClosingTail Q++[10]

def ClosingSyntheticRow (Q : Nat → List Nat) : EndpointRow :=
  (ClosingSyntheticTail Q,1,0)

theorem aligned_append_ten_of_forward_one
    (M : List Nat) (hForward : exitCarry M 0=1) :
    N152CarrySeparation.NeutralRunInverse.aligned (M++[10]) 0 1=
      N152CarrySeparation.NeutralRunInverse.aligned M 0 1++[2] := by
  have hRight : exitCarry ([10] : List Nat).reverse 1=1 := rfl
  have hSingle :
      N152CarrySeparation.NeutralRunInverse.aligned [10] 1 1=[2] := rfl
  simpa only [hRight,hForward,hSingle] using
    (N152CarrySeparation.NeutralRunInverse.aligned_append M [10] 0 1)

theorem closing_append_two_complete_map
    (A Y : List Nat) (hA : bounded A)
    (hMap : paddedScan A 1 0 (3+exitCarry A.reverse 0) 2=Y) :
    paddedScan (A++[2]) 1 0 (3+exitCarry (A++[2]).reverse 0) 2=Y++[4] := by
  have hReverse := small_final_zero_reverse A 2 (by decide)
  rw [hReverse]
  have hAppend := padded_scan_append_small A 1
    (3+exitCarry A.reverse 0) 2 2 hA (by decide) (by decide)
  exact hAppend.trans (congrArg (fun W : List Nat => W++[4]) hMap)

structure ClosingSyntheticTenMap (Q : Nat → List Nat) (Y : List Nat) : Prop where
  original_short : ClosingNineWholeMap Q Y
  synthetic_word : ClosingSyntheticTail Q=ClosingTail Q++[10]
  synthetic_length : (ClosingSyntheticTail Q).length=10
  synthetic_ne_actual : ClosingSyntheticTail Q≠ClosingTail Q
  synthetic_bounded : bounded (ClosingSyntheticTail Q)
  synthetic_aligned_bounded :
    bounded (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1)
  synthetic_alignment :
    N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1=
      ClosingImage Q++[2]
  synthetic_reverse : exitCarry (ClosingSyntheticTail Q).reverse 1=0
  target_length : Y.length=10
  complete_synthetic_map :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1)
      1 0
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1).reverse 0)
      2=Y++[4]
  synthetic_terminal : Terminal16State (ClosingSyntheticTail Q++[13]) 1
  synthetic_full_endpoint :
    ((ClosingSyntheticTail Q).take 10,
      exitCarry ((ClosingSyntheticTail Q).drop 10).reverse 1,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned
          (ClosingSyntheticTail Q) 0 1).drop 10).reverse 0)=ClosingSyntheticRow Q
  synthetic_head :
    (ClosingSyntheticTail Q).headD 0=4 ∨
      (ClosingSyntheticTail Q).headD 0=8 ∨ (ClosingSyntheticTail Q).headD 0=9
  synthetic_exact_check :
    terminal16ExactPrefixPossible (ClosingSyntheticTail Q) 1 1=true
  synthetic_raw_member : ClosingSyntheticRow Q∈ClosingOneRows Y []
  synthetic_filtered_member : ClosingSyntheticRow Q∈ClosingTerminalRows Y []
  synthetic_long_possible : ClosingLongRowPossible (ClosingSyntheticRow Q)=true

theorem closing_synthetic_ten_of_short
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hShort : ClosingNineWholeMap Q Y) :
    ClosingOpeningWholeState Q B n ∧ ClosingSyntheticTenMap Q Y := by
  have hLength : (ClosingSyntheticTail Q).length=10 := by
    simpa only [ClosingSyntheticTail,List.length_append,List.length_cons,List.length_nil]
      using congrArg (fun k : Nat => k+1) hShort.source_length
  have hDistinct : ClosingSyntheticTail Q≠ClosingTail Q := by
    intro hEqual
    have hEqualLength := congrArg List.length hEqual
    have hActualLength := hShort.source_length
    omega
  have hBound : bounded (ClosingSyntheticTail Q) := by
    intro x hx
    change x∈ClosingTail Q++[10] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hShort.source_bounded x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl
      decide
  have hAligned :
      N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1=
        ClosingImage Q++[2] :=
    aligned_append_ten_of_forward_one (ClosingTail Q) hShort.source_forward
  have hImageBound :
      bounded (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1) := by
    rw [hAligned]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hShort.image_bounded x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl
      decide
  have hTenReverse : exitCarry ([10] : List Nat).reverse 1=1 := rfl
  have hReverse : exitCarry (ClosingSyntheticTail Q).reverse 1=0 := by
    change exitCarry (ClosingTail Q++[10]).reverse 1=0
    rw [List.reverse_append,exit_append,hTenReverse]
    exact hShort.source_reverse
  have hYLength : Y.length=10 := by
    have h := hWhole.2.length_one
    simpa only [hShort.source_length,hShort.target_whole_word] using h.symm
  have hImageLength :
      (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1).length=10 :=
    (aligned_length (ClosingSyntheticTail Q) 0 1).trans hLength
  have hMap :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1)
        1 0
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1).reverse 0)
        2=Y++[4] := by
    rw [hAligned]
    exact closing_append_two_complete_map (ClosingImage Q) Y
      hShort.image_bounded hShort.complete_map
  have hTake : (ClosingSyntheticTail Q).take 10=ClosingSyntheticTail Q :=
    List.take_of_length_le (by omega)
  have hDrop : (ClosingSyntheticTail Q).drop 10=[] := by
    simpa only [hLength] using (List.drop_length (l:=ClosingSyntheticTail Q))
  have hImageDrop :
      (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1).drop 10=[] := by
    simpa only [hImageLength] using
      (List.drop_length
        (l:=N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1))
  have hEndpoint :
      ((ClosingSyntheticTail Q).take 10,
        exitCarry ((ClosingSyntheticTail Q).drop 10).reverse 1,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned
            (ClosingSyntheticTail Q) 0 1).drop 10).reverse 0)=ClosingSyntheticRow Q := by
    simp only [ClosingSyntheticRow,hTake,hDrop,hImageDrop,List.reverse_nil,exitCarry]
  have hSize : Y.length≤(ClosingSyntheticTail Q).length := by omega
  have hCover := prefix_preimages_with_ports_cover
    (ClosingSyntheticTail Q) [] Y [4] 0 1 1 0
    (3+exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1).reverse 0)
    2 hBound hImageBound (by decide) (by decide) (by decide) (by decide)
    hSize ⟨ClosingSyntheticTail Q,rfl⟩ hMap
  have hCoverExact :
      ClosingSyntheticRow Q∈prefixPreimagesWithPorts Y [] 0 1 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1).reverse 0)
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1).reverse 0) := by
    simpa only [hYLength,hEndpoint,hReverse] using hCover
  have hImageReverseBound :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1).reverse 0≤1 :=
    exit_bound
      (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1).reverse
      0 (by decide) (fun x hx => hImageBound x (List.mem_reverse.mp hx))
  have hImageBit :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1).reverse 0=0 ∨
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1).reverse 0=1 := by
    omega
  have hRaw : ClosingSyntheticRow Q∈ClosingOneRows Y [] := by
    unfold ClosingOneRows
    rcases hImageBit with h0 | h1
    · exact List.mem_append.mpr (Or.inl (by simpa only [h0] using hCoverExact))
    · exact List.mem_append.mpr (Or.inr (by simpa only [h1] using hCoverExact))
  have hTerminal : Terminal16State (ClosingSyntheticTail Q++[13]) 1 := by
    simpa only [ClosingSyntheticTail,List.append_assoc,List.cons_append,List.nil_append]
      using hShort.source_terminal
  have hTerminalBound : bounded (ClosingSyntheticTail Q++[13]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hBound x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl
      decide
  have hCheck : terminal16ExactPrefixPossible (ClosingSyntheticTail Q) 1 1=true :=
    terminal16_exact_prefix_possible_of_state (ClosingSyntheticTail Q) [13] 1 1
      hTerminalBound hTerminal rfl
  have hFiltered : ClosingSyntheticRow Q∈ClosingTerminalRows Y [] := by
    unfold ClosingTerminalRows
    exact List.mem_filter.mpr ⟨hRaw,hCheck⟩
  have hOriginalHeads := closing_head_choices_of_canonical Q hShort.head_rows
  have hHead :
      (ClosingSyntheticTail Q).headD 0=(ClosingTail Q).headD 0 := by
    cases hM : ClosingTail Q with
    | nil =>
      have hBad : (0 : Nat)=9 := by
        simpa only [hM,List.length_nil] using hShort.source_length
      cases hBad
    | cons m M =>
      simp only [ClosingSyntheticTail,hM,List.cons_append,List.headD_cons]
  have hHeads :
      (ClosingSyntheticTail Q).headD 0=4 ∨
        (ClosingSyntheticTail Q).headD 0=8 ∨ (ClosingSyntheticTail Q).headD 0=9 := by
    rw [hHead]
    exact hOriginalHeads
  have hPossible : ClosingLongRowPossible (ClosingSyntheticRow Q)=true := by
    unfold ClosingLongRowPossible ClosingSyntheticRow
    exact decide_eq_true ⟨hLength,hHeads,hCheck⟩
  exact ⟨hWhole,
    { original_short := hShort
      synthetic_word := rfl
      synthetic_length := hLength
      synthetic_ne_actual := hDistinct
      synthetic_bounded := hBound
      synthetic_aligned_bounded := hImageBound
      synthetic_alignment := hAligned
      synthetic_reverse := hReverse
      target_length := hYLength
      complete_synthetic_map := hMap
      synthetic_terminal := hTerminal
      synthetic_full_endpoint := hEndpoint
      synthetic_head := hHeads
      synthetic_exact_check := hCheck
      synthetic_raw_member := hRaw
      synthetic_filtered_member := hFiltered
      synthetic_long_possible := hPossible }⟩

theorem closing_ten_filtered_witness
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y) :
    ClosingOpeningWholeState Q B n ∧ ClosingFilteredCut Q [] 9 ∧
      exitCarry (ClosingTail Q) 0=1 ∧ exitCarry (ClosingTail Q).reverse 1=0 ∧
      ClosingCanonicalHeadRows Q ∧
      ∃ row : EndpointRow, row∈ClosingTerminalRows Y [] ∧
        ClosingLongRowPossible row=true ∧
        ((ClosingNineWholeMap Q Y ∧ ClosingSyntheticTenMap Q Y ∧
            row=ClosingSyntheticRow Q) ∨
         (10≤(ClosingTail Q).length ∧ ClosingFilteredCut Q [] 10 ∧
            Q 1=Y++(Q 1).drop 10 ∧ row=ClosingTailEndpoint Q 10)) := by
  obtain ⟨hParent,hNine,hForward,hReverse,hHeads,hCases⟩ :=
    closing_tail_nine_or_ten_cover Q B Y n hWhole hY hTake
  refine ⟨hParent,hNine,hForward,hReverse,hHeads,?_⟩
  rcases hCases with hShort | ⟨hLong,hTen,hSplit,hFiltered⟩
  · have hSynthetic := (closing_synthetic_ten_of_short Q B Y n hWhole hShort).2
    exact ⟨ClosingSyntheticRow Q,hSynthetic.synthetic_filtered_member,
      hSynthetic.synthetic_long_possible,Or.inl ⟨hShort,hSynthetic,rfl⟩⟩
  · have hOriginalHeads := closing_head_choices_of_canonical Q hHeads
    have hPrefixHead :
        ((ClosingTail Q).take 10).headD 0=(ClosingTail Q).headD 0 := by
      cases ClosingTail Q <;> rfl
    have hPrefixHeads :
        ((ClosingTail Q).take 10).headD 0=4 ∨
          ((ClosingTail Q).take 10).headD 0=8 ∨
          ((ClosingTail Q).take 10).headD 0=9 := by
      rw [hPrefixHead]
      exact hOriginalHeads
    have hPossible : ClosingLongRowPossible (ClosingTailEndpoint Q 10)=true := by
      unfold ClosingLongRowPossible ClosingTailEndpoint
      exact decide_eq_true ⟨hTen.source_prefix_length,hPrefixHeads,hTen.exact_check⟩
    exact ⟨ClosingTailEndpoint Q 10,hFiltered,hPossible,
      Or.inr ⟨hLong,hTen,hSplit,rfl⟩⟩

theorem closing_ten_possible_of_filtered_cover
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (rows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hCover : ∀ row, row∈ClosingTerminalRows Y [] → row∈rows) :
    ClosingOpeningWholeState Q B n ∧ rows.any ClosingLongRowPossible=true := by
  obtain ⟨hParent,hNine,hForward,hReverse,hHeads,row,hMember,hPossible,hOrigin⟩ :=
    closing_ten_filtered_witness Q B Y n hWhole hY hTake
  exact ⟨hParent,List.any_eq_true.mpr ⟨row,hCover row hMember,hPossible⟩⟩

theorem closing_ten_filtered_possible_of_whole
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y) :
    ClosingOpeningWholeState Q B n ∧
      (ClosingTerminalRows Y []).any ClosingLongRowPossible=true :=
  closing_ten_possible_of_filtered_cover Q B Y n (ClosingTerminalRows Y [])
    hWhole hY hTake (fun row hMember => hMember)

theorem closing_ten_rejected_by_filtered_cover
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (rows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hCover : ∀ row, row∈ClosingTerminalRows Y [] → row∈rows)
    (hReject : rows.any ClosingLongRowPossible=false) :
    False := by
  have hPossible :=
    (closing_ten_possible_of_filtered_cover Q B Y n rows hWhole hY hTake hCover).2
  rw [hPossible] at hReject
  cases hReject

#print axioms UniformCapLeftTailDynamics.ClosingSyntheticTenFilteredCover.aligned_append_ten_of_forward_one
#print axioms UniformCapLeftTailDynamics.ClosingSyntheticTenFilteredCover.closing_append_two_complete_map
#print axioms UniformCapLeftTailDynamics.ClosingSyntheticTenFilteredCover.closing_synthetic_ten_of_short
#print axioms UniformCapLeftTailDynamics.ClosingSyntheticTenFilteredCover.closing_ten_filtered_witness
#print axioms UniformCapLeftTailDynamics.ClosingSyntheticTenFilteredCover.closing_ten_possible_of_filtered_cover
#print axioms UniformCapLeftTailDynamics.ClosingSyntheticTenFilteredCover.closing_ten_filtered_possible_of_whole
#print axioms UniformCapLeftTailDynamics.ClosingSyntheticTenFilteredCover.closing_ten_rejected_by_filtered_cover
end ClosingSyntheticTenFilteredCover
end UniformCapLeftTailDynamics

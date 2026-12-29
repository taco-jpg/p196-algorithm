import P196.UniformCapLeftTailDynamics.RootEightClosingSyntheticTenFilteredCover

/-! The ten-cell closing witness determines the prefix and reverse endpoint
of the SAME actual Q0. In the short arm its source is synthetic M++[10],
whose aligned image is the whole Q0; in the long arm it is the actual
M prefix and the terminal [2] remains in the actual Q0 suffix.
The original whole parent and exact origin disjunction are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingTailFiniteCover ClosingSyntheticTenFilteredCover
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingTenSameZeroOrigin

theorem aligned_take_same_suffix_port
    (X : List Nat) (l h k : Nat) (hk : k≤X.length) :
    N152CarrySeparation.NeutralRunInverse.aligned (X.take k) l
        (exitCarry (X.drop k).reverse h)=
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).take k := by
  let G := N152CarrySeparation.NeutralRunInverse.aligned (X.take k) l
    (exitCarry (X.drop k).reverse h)
  let H := N152CarrySeparation.NeutralRunInverse.aligned (X.drop k)
    (exitCarry (X.take k) l) h
  have hSplit : N152CarrySeparation.NeutralRunInverse.aligned X l h=G++H := by
    simpa only [G,H,List.take_append_drop] using
      (N152CarrySeparation.NeutralRunInverse.aligned_append (X.take k) (X.drop k) l h)
  have hLength : G.length=k :=
    (aligned_length (X.take k) l (exitCarry (X.drop k).reverse h)).trans
      (List.length_take_of_le hk)
  have hTake : (N152CarrySeparation.NeutralRunInverse.aligned X l h).take k=G := by
    rw [hSplit,List.take_append_of_le_length (by omega)]
    exact List.take_of_length_le (by omega)
  exact hTake.symm

structure ClosingRowZeroOrigin (Q : Nat → List Nat) (row : EndpointRow) : Prop where
  zero_bounded : bounded (Q 0)
  zero_size : 10≤(Q 0).length
  zero_prefix_length : ((Q 0).take 10).length=10
  zero_prefix_image :
    (Q 0).take 10=
      N152CarrySeparation.NeutralRunInverse.aligned row.1 0 row.2.1
  zero_suffix_endpoint : exitCarry ((Q 0).drop 10).reverse 0=row.2.2
  complete_zero_split :
    Q 0=N152CarrySeparation.NeutralRunInverse.aligned row.1 0 row.2.1++
      (Q 0).drop 10
  complete_zero_reverse :
    exitCarry (Q 0).reverse 0=
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned row.1 0 row.2.1).reverse row.2.2

theorem closing_synthetic_zero_origin
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hSynthetic : ClosingSyntheticTenMap Q Y) :
    ClosingOpeningWholeState Q B n ∧
      Q 0=N152CarrySeparation.NeutralRunInverse.aligned
        (ClosingSyntheticTail Q) 0 1 ∧
      (Q 0).length=10 ∧ (Q 0).drop 10=[] ∧
      ClosingRowZeroOrigin Q (ClosingSyntheticRow Q) := by
  have hZero :
      Q 0=N152CarrySeparation.NeutralRunInverse.aligned (ClosingSyntheticTail Q) 0 1 :=
    hWhole.2.zero_word.trans hSynthetic.synthetic_alignment.symm
  have hLength : (Q 0).length=10 :=
    (congrArg List.length hZero).trans
      ((aligned_length (ClosingSyntheticTail Q) 0 1).trans hSynthetic.synthetic_length)
  have hSize : 10≤(Q 0).length := by omega
  have hTake : (Q 0).take 10=Q 0 := List.take_of_length_le (by omega)
  have hDrop : (Q 0).drop 10=[] := by
    simpa only [hLength] using (List.drop_length (l:=Q 0))
  have hPrefix :
      (Q 0).take 10=N152CarrySeparation.NeutralRunInverse.aligned
        (ClosingSyntheticRow Q).1 0 (ClosingSyntheticRow Q).2.1 :=
    hTake.trans hZero
  have hPort : exitCarry ((Q 0).drop 10).reverse 0=(ClosingSyntheticRow Q).2.2 := by
    simp only [hDrop,List.reverse_nil,exitCarry,ClosingSyntheticRow]
  have hSplit :
      Q 0=N152CarrySeparation.NeutralRunInverse.aligned
        (ClosingSyntheticRow Q).1 0 (ClosingSyntheticRow Q).2.1++(Q 0).drop 10 := by
    rw [←hPrefix,List.take_append_drop]
  have hReverse :
      exitCarry (Q 0).reverse 0=
        exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned
            (ClosingSyntheticRow Q).1 0 (ClosingSyntheticRow Q).2.1).reverse
          (ClosingSyntheticRow Q).2.2 := by
    rw [hSplit,List.reverse_append,exit_append,hPort]
  exact ⟨hWhole,hZero,hLength,hDrop,
    { zero_bounded := hWhole.1.1.2.2.zero_bounded
      zero_size := hSize
      zero_prefix_length := List.length_take_of_le hSize
      zero_prefix_image := hPrefix
      zero_suffix_endpoint := hPort
      complete_zero_split := hSplit
      complete_zero_reverse := hReverse }⟩

theorem closing_actual_zero_origin
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hLong : 10≤(ClosingTail Q).length) :
    ClosingOpeningWholeState Q B n ∧
      11≤(Q 0).length ∧
      (Q 0).drop 10=(ClosingImage Q).drop 10++[2] ∧
      ClosingRowZeroOrigin Q (ClosingTailEndpoint Q 10) := by
  have hImageSize : 10≤(ClosingImage Q).length := by
    simpa only [ClosingImage,aligned_length] using hLong
  have hZeroLength := hWhole.2.length_zero
  have hZeroLong : 11≤(Q 0).length := by omega
  have hSize : 10≤(Q 0).length := by omega
  have hAligned := aligned_take_same_suffix_port (ClosingTail Q) 0 1 10 hLong
  have hZeroTake : (Q 0).take 10=(ClosingImage Q).take 10 := by
    rw [hWhole.2.zero_word]
    exact List.take_append_of_le_length hImageSize
  have hPrefix :
      (Q 0).take 10=N152CarrySeparation.NeutralRunInverse.aligned
        (ClosingTailEndpoint Q 10).1 0 (ClosingTailEndpoint Q 10).2.1 :=
    hZeroTake.trans hAligned.symm
  have hZeroDrop : (Q 0).drop 10=(ClosingImage Q).drop 10++[2] := by
    rw [hWhole.2.zero_word]
    exact List.drop_append_of_le_length hImageSize
  have hPort : exitCarry ((Q 0).drop 10).reverse 0=(ClosingTailEndpoint Q 10).2.2 := by
    rw [hZeroDrop,small_final_zero_reverse ((ClosingImage Q).drop 10) 2 (by decide)]
    rfl
  have hSplit :
      Q 0=N152CarrySeparation.NeutralRunInverse.aligned
        (ClosingTailEndpoint Q 10).1 0 (ClosingTailEndpoint Q 10).2.1++(Q 0).drop 10 := by
    rw [←hPrefix,List.take_append_drop]
  have hReverse :
      exitCarry (Q 0).reverse 0=
        exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned
            (ClosingTailEndpoint Q 10).1 0 (ClosingTailEndpoint Q 10).2.1).reverse
          (ClosingTailEndpoint Q 10).2.2 := by
    rw [hSplit,List.reverse_append,exit_append,hPort]
  exact ⟨hWhole,hZeroLong,hZeroDrop,
    { zero_bounded := hWhole.1.1.2.2.zero_bounded
      zero_size := hSize
      zero_prefix_length := List.length_take_of_le hSize
      zero_prefix_image := hPrefix
      zero_suffix_endpoint := hPort
      complete_zero_split := hSplit
      complete_zero_reverse := hReverse }⟩

theorem closing_ten_same_zero_origin
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y) :
    ClosingOpeningWholeState Q B n ∧ ClosingFilteredCut Q [] 9 ∧
      exitCarry (ClosingTail Q) 0=1 ∧ exitCarry (ClosingTail Q).reverse 1=0 ∧
      ClosingCanonicalHeadRows Q ∧
      ∃ row : EndpointRow, row∈ClosingTerminalRows Y [] ∧
        ClosingLongRowPossible row=true ∧ ClosingRowZeroOrigin Q row ∧
        ((ClosingNineWholeMap Q Y ∧ ClosingSyntheticTenMap Q Y ∧
            row=ClosingSyntheticRow Q) ∨
         (10≤(ClosingTail Q).length ∧ ClosingFilteredCut Q [] 10 ∧
            Q 1=Y++(Q 1).drop 10 ∧ row=ClosingTailEndpoint Q 10)) := by
  obtain ⟨hParent,hNine,hForward,hReverse,hHeads,row,hMember,hPossible,hOrigin⟩ :=
    closing_ten_filtered_witness Q B Y n hWhole hY hTake
  have hZeroOrigin : ClosingRowZeroOrigin Q row := by
    rcases hOrigin with ⟨hShort,hSynthetic,hRow⟩ | ⟨hLong,hTen,hSplit,hRow⟩
    · obtain ⟨_,_,_,_,hZero⟩ :=
        closing_synthetic_zero_origin Q B Y n hWhole hSynthetic
      simpa only [hRow] using hZero
    · obtain ⟨_,_,_,hZero⟩ := closing_actual_zero_origin Q B n hWhole hLong
      simpa only [hRow] using hZero
  exact ⟨hParent,hNine,hForward,hReverse,hHeads,row,hMember,hPossible,hZeroOrigin,hOrigin⟩

#print axioms UniformCapLeftTailDynamics.ClosingTenSameZeroOrigin.aligned_take_same_suffix_port
#print axioms UniformCapLeftTailDynamics.ClosingTenSameZeroOrigin.closing_synthetic_zero_origin
#print axioms UniformCapLeftTailDynamics.ClosingTenSameZeroOrigin.closing_actual_zero_origin
#print axioms UniformCapLeftTailDynamics.ClosingTenSameZeroOrigin.closing_ten_same_zero_origin
end ClosingTenSameZeroOrigin
end UniformCapLeftTailDynamics

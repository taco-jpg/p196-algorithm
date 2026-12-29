import P196.UniformCapLeftTailDynamics.RootEightPaddedSuffixReverseCompatibility
import P196.UniformCapLeftTailDynamics.RootEightClosingTenSameZeroOrigin
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningPairedTerminalPrefix

/-! Compatibility between the original Q1-to-Q3 endpoint and the closing
M/A endpoint at the SAME cut. The endpoint pairs are not equated.
Only the two proved residual-state boundary implications are imposed.
The synthetic short origin and actual long origin remain distinct.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse CarryAnnotatedPrefixInverse
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingTailFiniteCover ClosingSyntheticTenFilteredCover
open ClosingTenSameZeroOrigin ClosingOpeningPairedTerminalPrefix
open PaddedSuffixReverseCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingOriginalOneEndpointCompatibility

def OriginalOneEndpoint (Q : Nat → List Nat) (k : Nat) : EndpointRow :=
  ((Q 1).take k,exitCarry ((Q 1).drop k).reverse 0,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop k).reverse 0)

def closingRowImage (row : EndpointRow) : List Nat :=
  N152CarrySeparation.NeutralRunInverse.aligned row.1 0 row.2.1

def closingRowInlet (row : EndpointRow) : Nat :=
  exitCarry (closingRowImage row) 1

def closingRowPad (row : EndpointRow) : Nat :=
  prefixSeamPad (closingRowImage row) row.2.2
    (3+exitCarry (closingRowImage row).reverse row.2.2)

abbrev ClosingOriginalEndpointCompatible (original row : EndpointRow) : Prop :=
  (closingRowPad row+closingRowInlet row<row.2.2 → original.2.1=0) ∧
  (row.2.2+10≤closingRowPad row+closingRowInlet row → original.2.1=1)

def closingOriginalEndpointPossible (original row : EndpointRow) : Bool :=
  decide (ClosingOriginalEndpointCompatible original row)

theorem closing_actual_original_endpoint_compatibility
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hk : k≤(ClosingTail Q).length) :
    ClosingOpeningWholeState Q B n ∧ k<(Q 1).length ∧
      closingRowImage (ClosingTailEndpoint Q k)=(ClosingImage Q).take k ∧
      paddedScan ((ClosingImage Q).drop k)
        (closingRowInlet (ClosingTailEndpoint Q k)) 0
        (closingRowPad (ClosingTailEndpoint Q k)) 2=(Q 1).drop k ∧
      exitCarry ((Q 1).drop k).reverse 0=exitCarry ((Q 1).drop k).reverse 1 ∧
      closingOriginalEndpointPossible
        (OriginalOneEndpoint Q k) (ClosingTailEndpoint Q k)=true := by
  have hImageSize : k≤(ClosingImage Q).length := by
    simpa only [ClosingImage,aligned_length] using hk
  have hLength := hWhole.2.length_one
  have hStrict : k<(Q 1).length := by omega
  have hImage :
      closingRowImage (ClosingTailEndpoint Q k)=(ClosingImage Q).take k := by
    simpa only [closingRowImage,ClosingTailEndpoint,ClosingImage] using
      (aligned_take_same_suffix_port (ClosingTail Q) 0 1 k hk)
  have hSplit : ClosingImage Q=(ClosingImage Q).take k++(ClosingImage Q).drop k :=
    (List.take_append_drop k (ClosingImage Q)).symm
  have hTotal :
      exitCarry (ClosingImage Q).reverse 0=
        exitCarry (closingRowImage (ClosingTailEndpoint Q k)).reverse
          (ClosingTailEndpoint Q k).2.2 := by
    rw [hSplit,List.reverse_append,exit_append,←hImage]
    all_goals rfl
  have hInlet :
      closingRowInlet (ClosingTailEndpoint Q k)=
        exitCarry ((ClosingImage Q).take k) 1 := by
    rw [closingRowInlet,hImage]
  have hPad :
      closingRowPad (ClosingTailEndpoint Q k)=
        prefixSeamPad ((ClosingImage Q).take k)
          (exitCarry ((ClosingImage Q).drop k).reverse 0)
          (3+exitCarry (ClosingImage Q).reverse 0) := by
    rw [closingRowPad,←hTotal,hImage]
    all_goals rfl
  have hCut0 := padded_scan_append_drop
    ((ClosingImage Q).take k) ((ClosingImage Q).drop k) 1 0
    (3+exitCarry (ClosingImage Q).reverse 0) 2
  have hCut :
      (Q 1).drop k=
        paddedScan ((ClosingImage Q).drop k)
          (exitCarry ((ClosingImage Q).take k) 1) 0
          (prefixSeamPad ((ClosingImage Q).take k)
            (exitCarry ((ClosingImage Q).drop k).reverse 0)
            (3+exitCarry (ClosingImage Q).reverse 0)) 2 := by
    simpa only [List.take_append_drop,List.length_take_of_le hImageSize,
      hWhole.2.same_one_map] using hCut0
  have hMap :
      paddedScan ((ClosingImage Q).drop k)
        (closingRowInlet (ClosingTailEndpoint Q k)) 0
        (closingRowPad (ClosingTailEndpoint Q k)) 2=(Q 1).drop k := by
    simpa only [hInlet,hPad] using hCut.symm
  have hG : bounded (closingRowImage (ClosingTailEndpoint Q k)) := by
    rw [hImage]
    intro x hx
    apply hWhole.2.image_bounded x
    have hm : x∈(ClosingImage Q).take k++(ClosingImage Q).drop k :=
      List.mem_append.mpr (Or.inl hx)
    simpa only [List.take_append_drop] using hm
  have hH : bounded ((ClosingImage Q).drop k) := by
    intro x hx
    apply hWhole.2.image_bounded x
    have hm : x∈(ClosingImage Q).take k++(ClosingImage Q).drop k :=
      List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hU : bounded ((Q 1).drop k) := by
    intro x hx
    apply hWhole.1.1.2.2.one_bounded x
    have hm : x∈(Q 1).take k++(Q 1).drop k :=
      List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hi : closingRowInlet (ClosingTailEndpoint Q k)≤1 :=
    exit_bound (closingRowImage (ClosingTailEndpoint Q k)) 1 (by decide) hG
  obtain ⟨_,hPaired⟩ :=
    closing_one_paired_terminal_prefix Q B n k hWhole (Nat.le_of_lt hStrict)
  have hPorts :
      exitCarry ((Q 1).drop k).reverse 0=exitCarry ((Q 1).drop k).reverse 1 := by
    rcases hPaired.boundary with ⟨_,hEqual⟩ | ⟨hFull,_,_,_⟩
    · exact hEqual
    · omega
  have hConstraints := padded_seam_endpoint_constraints
    ((ClosingImage Q).drop k) ((Q 1).drop k)
    (closingRowInlet (ClosingTailEndpoint Q k))
    (closingRowPad (ClosingTailEndpoint Q k)) hH hU hi hMap
  have hCompatible :
      ClosingOriginalEndpointCompatible (OriginalOneEndpoint Q k)
        (ClosingTailEndpoint Q k) := by
    constructor
    · intro hNegative
      have hZero := hConstraints.1 hNegative
      change exitCarry ((Q 1).drop k).reverse 0=0
      exact hPorts.trans hZero
    · intro hHigh
      have hOne := hConstraints.2 hHigh
      change exitCarry ((Q 1).drop k).reverse 0=1
      exact hPorts.trans hOne
  have hPossible :
      closingOriginalEndpointPossible
        (OriginalOneEndpoint Q k) (ClosingTailEndpoint Q k)=true :=
    decide_eq_true hCompatible
  exact ⟨hWhole,hStrict,hImage,hMap,hPorts,hPossible⟩

theorem closing_synthetic_original_endpoint_compatibility
    (Q : Nat → List Nat) (Y : List Nat) (original : EndpointRow)
    (hSynthetic : ClosingSyntheticTenMap Q Y) :
    ClosingSyntheticTenMap Q Y ∧
      closingRowPad (ClosingSyntheticRow Q)+closingRowInlet (ClosingSyntheticRow Q)=2 ∧
      closingOriginalEndpointPossible original (ClosingSyntheticRow Q)=true := by
  let G := closingRowImage (ClosingSyntheticRow Q)
  have hLength : G.length=10 :=
    (aligned_length (ClosingSyntheticTail Q) 0 1).trans hSynthetic.synthetic_length
  have hMap :
      paddedScan G 1 0 (3+exitCarry G.reverse 0) 2=Y++[4] := by
    simpa only [G,closingRowImage,ClosingSyntheticRow] using
      hSynthetic.complete_synthetic_map
  have hLengthY : Y.length=10 := hSynthetic.target_length
  have hDropY : Y.drop 10=[] := by
    simpa only [hLengthY] using (List.drop_length (l:=Y))
  have hTarget : (Y++[4]).drop 10=[4] := by
    rw [List.drop_append_of_le_length (by omega : 10≤Y.length),hDropY,List.nil_append]
  have hCut0 := padded_scan_append_drop G [] 1 0 (3+exitCarry G.reverse 0) 2
  have hCut :
      (paddedScan G 1 0 (3+exitCarry G.reverse 0) 2).drop 10=
        paddedScan [] (closingRowInlet (ClosingSyntheticRow Q)) 0
          (closingRowPad (ClosingSyntheticRow Q)) 2 := by
    simpa only [List.append_nil,List.reverse_nil,exitCarry,hLength] using hCut0
  rw [hMap,hTarget] at hCut
  have hNil :
      paddedScan [] (closingRowInlet (ClosingSyntheticRow Q)) 0
        (closingRowPad (ClosingSyntheticRow Q)) 2=
      [2+closingRowInlet (ClosingSyntheticRow Q)+closingRowPad (ClosingSyntheticRow Q)] := rfl
  have hCell := congrArg (fun X : List Nat => X.headD 0) (hCut.trans hNil)
  have hSum :
      closingRowPad (ClosingSyntheticRow Q)+closingRowInlet (ClosingSyntheticRow Q)=2 := by
    simp only [List.headD_cons] at hCell
    omega
  have hCompatible :
      ClosingOriginalEndpointCompatible original (ClosingSyntheticRow Q) := by
    constructor
    · intro hNegative
      have hImpossible :
          closingRowPad (ClosingSyntheticRow Q)+closingRowInlet (ClosingSyntheticRow Q)<0 :=
        hNegative
      omega
    · intro hHigh
      have hImpossible :
          10≤closingRowPad (ClosingSyntheticRow Q)+closingRowInlet (ClosingSyntheticRow Q) :=
        hHigh
      omega
  have hPossible :
      closingOriginalEndpointPossible original (ClosingSyntheticRow Q)=true :=
    decide_eq_true hCompatible
  exact ⟨hSynthetic,hSum,hPossible⟩

theorem closing_ten_original_endpoint_compatibility
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y) :
    ClosingOpeningWholeState Q B n ∧ ClosingFilteredCut Q [] 9 ∧
      exitCarry (ClosingTail Q) 0=1 ∧ exitCarry (ClosingTail Q).reverse 1=0 ∧
      ClosingCanonicalHeadRows Q ∧
      ∃ row : EndpointRow, row∈ClosingTerminalRows Y [] ∧
        ClosingLongRowPossible row=true ∧ ClosingRowZeroOrigin Q row ∧
        closingOriginalEndpointPossible (OriginalOneEndpoint Q 10) row=true ∧
        ((ClosingNineWholeMap Q Y ∧ ClosingSyntheticTenMap Q Y ∧
            row=ClosingSyntheticRow Q) ∨
         (10≤(ClosingTail Q).length ∧ ClosingFilteredCut Q [] 10 ∧
            Q 1=Y++(Q 1).drop 10 ∧ row=ClosingTailEndpoint Q 10)) := by
  obtain ⟨hParent,hNine,hForward,hReverse,hHeads,row,hMember,hLongPossible,hZero,hOrigin⟩ :=
    closing_ten_same_zero_origin Q B Y n hWhole hY hTake
  have hCompatible :
      closingOriginalEndpointPossible (OriginalOneEndpoint Q 10) row=true := by
    rcases hOrigin with ⟨hShort,hSynthetic,hRow⟩ | ⟨hLong,hTen,hSplit,hRow⟩
    · obtain ⟨_,_,hPass⟩ :=
        closing_synthetic_original_endpoint_compatibility Q Y
          (OriginalOneEndpoint Q 10) hSynthetic
      simpa only [hRow] using hPass
    · obtain ⟨_,_,_,_,_,hPass⟩ :=
        closing_actual_original_endpoint_compatibility Q B n 10 hWhole hLong
      simpa only [hRow] using hPass
  exact ⟨hParent,hNine,hForward,hReverse,hHeads,row,hMember,hLongPossible,
    hZero,hCompatible,hOrigin⟩

#print axioms UniformCapLeftTailDynamics.ClosingOriginalOneEndpointCompatibility.closing_actual_original_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.ClosingOriginalOneEndpointCompatibility.closing_synthetic_original_endpoint_compatibility
#print axioms UniformCapLeftTailDynamics.ClosingOriginalOneEndpointCompatibility.closing_ten_original_endpoint_compatibility
end ClosingOriginalOneEndpointCompatibility
end UniformCapLeftTailDynamics

import P196.UniformCapLeftTailDynamics.RootEightClosingShortOneAnnotatedCut

/-! Finite covers for the same canonical closing word.
No inverse row is selected independently of the actual parent.
The short branch uses a complete nine-cell source and the original Q1
endpoint pair (0,0); the long branch uses the exact terminal prefix check.
The finite row lists are explicit parameters with explicit coverage proofs.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingShortOneAnnotatedCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingTailFiniteCover

def ClosingActualOneRow (Q : Nat → List Nat) : EndpointRow :=
  ((Q 1).take 10,exitCarry ((Q 1).drop 10).reverse 0,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop 10).reverse 0)

def ClosingFiniteShortCover (Y : List Nat) (rows : List EndpointRow) : Prop :=
  ∀ row, row∈ClosingOneRows (Y.take 9) [] → row∈rows

def ClosingFiniteLongCover (Y : List Nat) (rows : List EndpointRow) : Prop :=
  ∀ row, row∈ClosingOneRows Y [] → row∈rows

def ClosingShortRowPossible (Y : List Nat) (row : EndpointRow) : Bool :=
  decide (row.1.length=9 ∧ row.2.1=1 ∧ row.2.2=0 ∧
    exitCarry row.1 0=1 ∧ exitCarry row.1.reverse 1=0 ∧
    (row.1.headD 0=4 ∨ row.1.headD 0=8 ∨ row.1.headD 0=9) ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned row.1 0 1)
      1 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned row.1 0 1).reverse 0)
      2=Y)

def ClosingLongRowPossible (row : EndpointRow) : Bool :=
  decide (row.1.length=10 ∧
    (row.1.headD 0=4 ∨ row.1.headD 0=8 ∨ row.1.headD 0=9) ∧
    terminal16ExactPrefixPossible row.1 1 row.2.1=true)

def ClosingFinitePossible
    (oneRow : EndpointRow) (shortRows longRows : List EndpointRow) : Bool :=
  (decide (oneRow.2.1=0 ∧ oneRow.2.2=0) &&
      shortRows.any (ClosingShortRowPossible oneRow.1)) ||
    longRows.any ClosingLongRowPossible

theorem closing_head_choices_of_canonical
    (Q : Nat → List Nat) (hHeads : ClosingCanonicalHeadRows Q) :
    (ClosingTail Q).headD 0=4 ∨ (ClosingTail Q).headD 0=8 ∨
      (ClosingTail Q).headD 0=9 := by
  obtain ⟨T,hT,hRows⟩ := hHeads
  rcases hRows with ⟨h8,h4,hR,hS⟩ | ⟨h17,h8,hR,hS⟩ | ⟨h18,h9,hR,hS⟩
  · exact Or.inl (by simpa only [h4,List.headD_cons])
  · exact Or.inr (Or.inl (by simpa only [h8,List.headD_cons]))
  · exact Or.inr (Or.inr (by simpa only [h9,List.headD_cons]))

theorem closing_tail_finite_alternatives
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (shortRows longRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hShortCover : ClosingFiniteShortCover Y shortRows)
    (hLongCover : ClosingFiniteLongCover Y longRows) :
    ClosingOpeningWholeState Q B n ∧ ClosingFilteredCut Q [] 9 ∧
      exitCarry (ClosingTail Q) 0=1 ∧
      exitCarry (ClosingTail Q).reverse 1=0 ∧ ClosingCanonicalHeadRows Q ∧
      ((ClosingNineWholeMap Q Y ∧ ClosingShortOneAnnotation Q Y ∧
          (ClosingTail Q,1,0)∈shortRows ∧
          ClosingShortRowPossible Y (ClosingTail Q,1,0)=true) ∨
       (10≤(ClosingTail Q).length ∧ ClosingFilteredCut Q [] 10 ∧
          Q 1=Y++(Q 1).drop 10 ∧
          ClosingTailEndpoint Q 10∈ClosingTerminalRows Y [] ∧
          ClosingTailEndpoint Q 10∈longRows ∧
          ClosingLongRowPossible (ClosingTailEndpoint Q 10)=true)) := by
  obtain ⟨hParent,hNine,hForward,hReverse,hHeads,hCases⟩ :=
    closing_tail_nine_or_ten_cover Q B Y n hWhole hY hTake
  have hHeadChoices := closing_head_choices_of_canonical Q hHeads
  refine ⟨hParent,hNine,hForward,hReverse,hHeads,?_⟩
  rcases hCases with hShort | ⟨hLong,hTen,hSplit,hFiltered⟩
  · have hRaw : (ClosingTail Q,1,0)∈ClosingOneRows (Y.take 9) [] :=
      (List.mem_filter.mp hShort.filtered_whole_source).1
    have hMember : (ClosingTail Q,1,0)∈shortRows :=
      hShortCover (ClosingTail Q,1,0) hRaw
    have hCheck : ClosingShortRowPossible Y (ClosingTail Q,1,0)=true := by
      unfold ClosingShortRowPossible
      exact decide_eq_true
        ⟨hShort.source_length,rfl,rfl,hShort.source_forward,hShort.source_reverse,
          hHeadChoices,hShort.complete_map⟩
    have hOne := (closing_short_one_annotated_cut Q B Y n hWhole hShort).2.2
    exact Or.inl ⟨hShort,hOne,hMember,hCheck⟩
  · have hRaw : ClosingTailEndpoint Q 10∈ClosingOneRows Y [] :=
      (List.mem_filter.mp hFiltered).1
    have hMember : ClosingTailEndpoint Q 10∈longRows :=
      hLongCover (ClosingTailEndpoint Q 10) hRaw
    have hPrefixHead :
        ((ClosingTail Q).take 10).headD 0=(ClosingTail Q).headD 0 := by
      cases ClosingTail Q <;> rfl
    have hPrefixHeads :
        ((ClosingTail Q).take 10).headD 0=4 ∨
        ((ClosingTail Q).take 10).headD 0=8 ∨
        ((ClosingTail Q).take 10).headD 0=9 := by
      rw [hPrefixHead]
      exact hHeadChoices
    have hCheck : ClosingLongRowPossible (ClosingTailEndpoint Q 10)=true := by
      unfold ClosingLongRowPossible ClosingTailEndpoint
      exact decide_eq_true ⟨hTen.source_prefix_length,hPrefixHeads,hTen.exact_check⟩
    exact Or.inr ⟨hLong,hTen,hSplit,hFiltered,hMember,hCheck⟩

theorem closing_tail_finite_possible_of_whole
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (shortRows longRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hShortCover : ClosingFiniteShortCover Y shortRows)
    (hLongCover : ClosingFiniteLongCover Y longRows) :
    ClosingOpeningWholeState Q B n ∧
      ClosingFinitePossible (ClosingActualOneRow Q) shortRows longRows=true := by
  obtain ⟨hParent,hNine,hForward,hReverse,hHeads,hCases⟩ :=
    closing_tail_finite_alternatives Q B Y n shortRows longRows
      hWhole hY hTake hShortCover hLongCover
  refine ⟨hParent,?_⟩
  rcases hCases with ⟨hShort,hOne,hMember,hCheck⟩ |
      ⟨hLong,hTen,hSplit,hFiltered,hMember,hCheck⟩
  · have hPair :
        decide ((ClosingActualOneRow Q).2.1=0 ∧
          (ClosingActualOneRow Q).2.2=0)=true :=
      decide_eq_true ⟨hOne.source_endpoint_zero,hOne.image_endpoint_zero⟩
    have hAny :
        shortRows.any (ClosingShortRowPossible (ClosingActualOneRow Q).1)=true := by
      apply List.any_eq_true.mpr
      refine ⟨(ClosingTail Q,1,0),hMember,?_⟩
      change ClosingShortRowPossible ((Q 1).take 10) (ClosingTail Q,1,0)=true
      rw [hTake]
      exact hCheck
    unfold ClosingFinitePossible
    rw [hPair,hAny]
    exact Bool.true_or _
  · have hAny : longRows.any ClosingLongRowPossible=true :=
      List.any_eq_true.mpr ⟨ClosingTailEndpoint Q 10,hMember,hCheck⟩
    unfold ClosingFinitePossible
    rw [hAny]
    exact Bool.or_true _

theorem closing_tail_finite_possible_at_actual_row
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (oneRow : EndpointRow) (shortRows longRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hRow : ClosingActualOneRow Q=oneRow)
    (hShortCover : ClosingFiniteShortCover Y shortRows)
    (hLongCover : ClosingFiniteLongCover Y longRows) :
    ClosingOpeningWholeState Q B n ∧ ClosingActualOneRow Q=oneRow ∧
      ClosingFinitePossible oneRow shortRows longRows=true := by
  obtain ⟨hParent,hPossible⟩ :=
    closing_tail_finite_possible_of_whole Q B Y n shortRows longRows
      hWhole hY hTake hShortCover hLongCover
  exact ⟨hParent,hRow,by simpa only [hRow] using hPossible⟩

theorem closing_tail_rejected_by_finite_check
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (shortRows longRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hShortCover : ClosingFiniteShortCover Y shortRows)
    (hLongCover : ClosingFiniteLongCover Y longRows)
    (hReject : ClosingFinitePossible (ClosingActualOneRow Q) shortRows longRows=false) :
    False := by
  have hPossible :=
    (closing_tail_finite_possible_of_whole Q B Y n shortRows longRows
      hWhole hY hTake hShortCover hLongCover).2
  rw [hPossible] at hReject
  cases hReject

#print axioms UniformCapLeftTailDynamics.ClosingTailFiniteCover.closing_head_choices_of_canonical
#print axioms UniformCapLeftTailDynamics.ClosingTailFiniteCover.closing_tail_finite_alternatives
#print axioms UniformCapLeftTailDynamics.ClosingTailFiniteCover.closing_tail_finite_possible_of_whole
#print axioms UniformCapLeftTailDynamics.ClosingTailFiniteCover.closing_tail_finite_possible_at_actual_row
#print axioms UniformCapLeftTailDynamics.ClosingTailFiniteCover.closing_tail_rejected_by_finite_check
end ClosingTailFiniteCover
end UniformCapLeftTailDynamics

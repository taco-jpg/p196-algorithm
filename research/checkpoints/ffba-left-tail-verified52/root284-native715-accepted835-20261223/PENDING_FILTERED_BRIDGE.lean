import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightClosingTailFiniteCover

/-! Terminal-filtered coverage for the same closing source and opening word.
The existing arbitrary-inlet node lemmas supply the two outer-one roots.
Only terminal-filtered covers are required from a finite certificate.
The existing row checks and whole-map alternatives are reused symbolically.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingShortOneAnnotatedCut ClosingTailFiniteCover
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingTerminalFilteredCoverage

abbrev ClosingTerminalCover
    (ys seed : List Nat) (output : List EndpointRow) : Prop :=
  ∀ row, row∈ClosingTerminalRows ys seed → row∈output

abbrev ClosingFiniteTerminalShortCover
    (Y : List Nat) (rows : List EndpointRow) : Prop :=
  ClosingTerminalCover (Y.take 9) [] rows

abbrev ClosingFiniteTerminalLongCover
    (Y : List Nat) (rows : List EndpointRow) : Prop :=
  ClosingTerminalCover Y [] rows

theorem closing_terminal_cover_of_filtered_roots
    (ys seed : List Nat) (zeroOutput oneOutput : List EndpointRow)
    (hZero : FilteredNodeCoverage ys seed 0 1 0 0 3 1 zeroOutput)
    (hOne : FilteredNodeCoverage ys seed 0 1 0 1 4 1 oneOutput) :
    ClosingTerminalCover ys seed (zeroOutput++oneOutput) := by
  intro row hMember
  have hFiltered :
      row∈(ClosingOneRows ys seed).filter
        (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion :
      row∈prefixPreimagesWithPorts ys seed 0 1 0 0 3++
        prefixPreimagesWithPorts ys seed 0 1 0 1 4 := hRaw
  rcases List.mem_append.mp hUnion with hZeroRow | hOneRow
  · exact List.mem_append.mpr (Or.inl (hZero row hZeroRow hCheck))
  · exact List.mem_append.mpr (Or.inr (hOne row hOneRow hCheck))

theorem closing_tail_terminal_finite_alternatives
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (shortRows longRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hShortCover : ClosingFiniteTerminalShortCover Y shortRows)
    (hLongCover : ClosingFiniteTerminalLongCover Y longRows) :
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
  have hRawShortCover :
      ClosingFiniteShortCover Y (ClosingOneRows (Y.take 9) []) := by
    intro row hRow
    exact hRow
  have hRawLongCover :
      ClosingFiniteLongCover Y (ClosingOneRows Y []) := by
    intro row hRow
    exact hRow
  obtain ⟨hParent,hNine,hForward,hReverse,hHeads,hCases⟩ :=
    closing_tail_finite_alternatives Q B Y n
      (ClosingOneRows (Y.take 9) []) (ClosingOneRows Y [])
      hWhole hY hTake hRawShortCover hRawLongCover
  refine ⟨hParent,hNine,hForward,hReverse,hHeads,?_⟩
  rcases hCases with ⟨hShort,hOne,hRawMember,hCheck⟩ |
      ⟨hLong,hTen,hSplit,hFiltered,hRawMember,hCheck⟩
  · have hMember : (ClosingTail Q,1,0)∈shortRows :=
      hShortCover (ClosingTail Q,1,0) hShort.filtered_whole_source
    exact Or.inl ⟨hShort,hOne,hMember,hCheck⟩
  · have hMember : ClosingTailEndpoint Q 10∈longRows :=
      hLongCover (ClosingTailEndpoint Q 10) hFiltered
    exact Or.inr ⟨hLong,hTen,hSplit,hFiltered,hMember,hCheck⟩

theorem closing_tail_terminal_finite_possible_of_whole
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (shortRows longRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hShortCover : ClosingFiniteTerminalShortCover Y shortRows)
    (hLongCover : ClosingFiniteTerminalLongCover Y longRows) :
    ClosingOpeningWholeState Q B n ∧
      ClosingFinitePossible (ClosingActualOneRow Q) shortRows longRows=true := by
  obtain ⟨hParent,hNine,hForward,hReverse,hHeads,hCases⟩ :=
    closing_tail_terminal_finite_alternatives Q B Y n shortRows longRows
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

theorem closing_tail_terminal_finite_possible_at_actual_row
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (oneRow : EndpointRow) (shortRows longRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hRow : ClosingActualOneRow Q=oneRow)
    (hShortCover : ClosingFiniteTerminalShortCover Y shortRows)
    (hLongCover : ClosingFiniteTerminalLongCover Y longRows) :
    ClosingOpeningWholeState Q B n ∧ ClosingActualOneRow Q=oneRow ∧
      ClosingFinitePossible oneRow shortRows longRows=true := by
  obtain ⟨hParent,hPossible⟩ :=
    closing_tail_terminal_finite_possible_of_whole Q B Y n shortRows longRows
      hWhole hY hTake hShortCover hLongCover
  exact ⟨hParent,hRow,by simpa only [hRow] using hPossible⟩

theorem closing_tail_rejected_by_terminal_finite_check
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (shortRows longRows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hShortCover : ClosingFiniteTerminalShortCover Y shortRows)
    (hLongCover : ClosingFiniteTerminalLongCover Y longRows)
    (hReject : ClosingFinitePossible (ClosingActualOneRow Q) shortRows longRows=false) :
    False := by
  have hPossible :=
    (closing_tail_terminal_finite_possible_of_whole Q B Y n shortRows longRows
      hWhole hY hTake hShortCover hLongCover).2
  rw [hPossible] at hReject
  cases hReject

end ClosingTerminalFilteredCoverage
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingTerminalFilteredCoverage.closing_terminal_cover_of_filtered_roots
#print axioms UniformCapLeftTailDynamics.ClosingTerminalFilteredCoverage.closing_tail_terminal_finite_alternatives
#print axioms UniformCapLeftTailDynamics.ClosingTerminalFilteredCoverage.closing_tail_terminal_finite_possible_of_whole
#print axioms UniformCapLeftTailDynamics.ClosingTerminalFilteredCoverage.closing_tail_terminal_finite_possible_at_actual_row
#print axioms UniformCapLeftTailDynamics.ClosingTerminalFilteredCoverage.closing_tail_rejected_by_terminal_finite_check

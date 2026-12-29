import P196.UniformCapLeftTailDynamics.RootEightClosingSavedPairThirtySevenEndpointOne

/-! Shared consumers for the remaining saved original-endpoint restrictions.
The prior finite witness and the first saved certificate are reused.
A row-forcing premise concerns the original source endpoint only.
The original image endpoint and the synthetic-short alternative are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingTailFiniteCover ClosingSyntheticTenFilteredCover
open ClosingOriginalOneEndpointCompatibility ClosingOriginalEndpointFiniteCover
open ClosingTerminalFilteredCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSavedEndpointRestrictionShared

abbrev TailPortState := Nat × Nat × Nat × Nat × Nat

abbrev SavedTailCoverage
    (tail : List Nat) (states : List TailPortState)
    (rows : TailPortState → List EndpointRow) : Prop :=
  ∀ state, state∈states →
    PlainNodeCoverage tail [] state.1 state.2.1 state.2.2.1
      state.2.2.2.1 state.2.2.2.2 (rows state)

abbrev ClosingRowForcesSource (row : EndpointRow) (source : Nat) : Prop :=
  (source=0 ∧ closingRowPad row+closingRowInlet row<row.2.2) ∨
  (source=1 ∧ row.2.2+10≤closingRowPad row+closingRowInlet row)

theorem empty_plain_node_coverage
    (y : Nat) (tail seed : List Nat) (l i r s p : Nat)
    (hEdges : prefixPortTransitions y seed l i r s p=[]) :
    PlainNodeCoverage (y::tail) seed l i r s p [] := by
  apply prefix_cons_cover_of_edges y tail seed l i r s p []
    (fun row => row∈[]) hEdges
  intro edge hEdge
  cases hEdge

theorem compatible_row_forces_original_source
    (original row : EndpointRow) (source : Nat)
    (hForce : ClosingRowForcesSource row source)
    (hCompatible : closingOriginalEndpointPossible original row=true) :
    original.2.1=source := by
  have hDecision : decide (ClosingOriginalEndpointCompatible original row)=true :=
    hCompatible
  have hProp : ClosingOriginalEndpointCompatible original row :=
    of_decide_eq_true hDecision
  rcases hForce with ⟨rfl,hLow⟩ | ⟨rfl,hHigh⟩
  · exact hProp.1 hLow
  · exact hProp.2 hHigh

theorem closing_ten_original_source_from_finite_rows
    (Q : Nat → List Nat) (B Y : List Nat) (n source : Nat)
    (rows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hCover : ClosingTerminalCover Y [] rows)
    (hForce : ∀ row, row∈rows → ClosingRowForcesSource row source) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=source := by
  obtain ⟨hParent,_,_,_,_,row,_,hMember,_,_,hCompatible,_⟩ :=
    closing_ten_original_finite_witness Q B Y n rows hWhole hY hTake hCover
  exact ⟨hParent,compatible_row_forces_original_source
    (OriginalOneEndpoint Q 10) row source (hForce row hMember) hCompatible⟩

theorem closing_ten_original_wrong_source_impossible
    (Q : Nat → List Nat) (B Y : List Nat)
    (n source forbidden image : Nat) (rows : List EndpointRow)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hCover : ClosingTerminalCover Y [] rows)
    (hForce : ∀ row, row∈rows → ClosingRowForcesSource row source)
    (hOriginal : OriginalOneEndpoint Q 10=(Y,forbidden,image))
    (hDifferent : forbidden≠source) :
    False := by
  have hForced :=
    (closing_ten_original_source_from_finite_rows Q B Y n source rows
      hWhole hY hTake hCover hForce).2
  have hSource : exitCarry ((Q 1).drop 10).reverse 0=forbidden :=
    congrArg (fun row : EndpointRow => row.2.1) hOriginal
  exact hDifferent (hSource.symm.trans hForced)

end ClosingSavedEndpointRestrictionShared
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionShared.empty_plain_node_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionShared.compatible_row_forces_original_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionShared.closing_ten_original_source_from_finite_rows
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionShared.closing_ten_original_wrong_source_impossible

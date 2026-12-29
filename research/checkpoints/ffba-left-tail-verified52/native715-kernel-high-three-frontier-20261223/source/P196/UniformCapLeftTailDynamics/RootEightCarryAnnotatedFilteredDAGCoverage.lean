import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedMemberEndpoints
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExactPrefixSteps

/-! Filtered node coverage with exact inherited endpoint rows.
Normal and two-cell steps share child certificates keyed by terminal state.
Escape branches may use ordinary child coverage. No inverse is evaluated
by these generic proofs. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open CarryAnnotatedPrefixInverse CarryAnnotatedMemberEndpoints
open CarryAnnotatedDAGCoverage TerminalSixteenExactReversePrefixBounds
open TerminalSixteenExactPrefixSteps
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace CarryAnnotatedFilteredDAGCoverage

abbrev PlainNodeCoverage
    (ys seed : List Nat) (l i r s p : Nat)
    (output : List EndpointRow) : Prop :=
  PrefixPortCover ys seed l i r s p (fun row => row∈output)

abbrev FilteredNodeCoverage
    (ys seed : List Nat) (l i r s p b : Nat)
    (output : List EndpointRow) : Prop :=
  PrefixPortCover ys seed l i r s p
    (fun row => terminal16ExactPrefixPossible row.1 b row.2.1=true →
      row∈output)

abbrev FilteredPrependCoverage
    (a b : Nat) (ys seed : List Nat) (l i r s p : Nat)
    (output : List EndpointRow) : Prop :=
  PrefixPortCover ys seed l i r s p
    (fun row => terminal16ExactPrefixPossible (a::row.1) b row.2.1=true →
      prependEndpoint a row∈output)

abbrev FilteredDoublePrependCoverage
    (a z b : Nat) (ys seed : List Nat) (l i r s p : Nat)
    (output : List EndpointRow) : Prop :=
  PrefixPortCover ys seed l i r s p
    (fun row => terminal16ExactPrefixPossible (a::z::row.1) b row.2.1=true →
      prependEndpoint a (prependEndpoint z row)∈output)

theorem plain_node_nil
    (seed : List Nat) (l i r s p : Nat) (output : List EndpointRow)
    (hLeaf : ([],r,s)∈output) :
    PlainNodeCoverage [] seed l i r s p output :=
  prefix_nil_cover seed l i r s p (fun row => row∈output) hLeaf

theorem plain_prepend_child
    (a : Nat) (ys seed : List Nat) (l i r s p : Nat)
    (output : List EndpointRow)
    (hChild : PlainNodeCoverage ys seed l i r s p output) :
    PrefixPortCover ys seed l i r s p
      (fun row => prependEndpoint a row∈output.map (prependEndpoint a)) := by
  intro row hRow
  exact List.mem_map.mpr ⟨row,hChild row hRow,rfl⟩

theorem plain_node_cons
    (y : Nat) (ys seed : List Nat) (l i r s p : Nat)
    (edges : List PrefixTransition) (outputs : PrefixTransition → List EndpointRow)
    (hEdges : prefixPortTransitions y seed l i r s p=edges)
    (hChildren : ∀ edge, edge∈edges →
      PrefixTransitionCover ys seed l i (fun row => row∈outputs edge) edge) :
    PlainNodeCoverage (y::ys) seed l i r s p (edges.flatMap outputs) := by
  apply prefix_cons_cover_of_edges y ys seed l i r s p edges
    (fun row => row∈edges.flatMap outputs) hEdges
  intro edge hEdge row hRow
  exact List.mem_flatMap.mpr ⟨edge,hEdge,hChildren edge hEdge row hRow⟩

theorem filtered_node_nil
    (seed : List Nat) (l i r s p b : Nat) (output : List EndpointRow)
    (hLeaf : ([],r,s)∈output) :
    FilteredNodeCoverage [] seed l i r s p b output := by
  apply prefix_nil_cover seed l i r s p
    (fun row => terminal16ExactPrefixPossible row.1 b row.2.1=true →
      row∈output)
  intro _
  exact hLeaf

theorem filtered_node_cons
    (y : Nat) (ys seed : List Nat) (l i r s p b : Nat)
    (edges : List PrefixTransition) (outputs : PrefixTransition → List EndpointRow)
    (hEdges : prefixPortTransitions y seed l i r s p=edges)
    (hChildren : ∀ edge, edge∈edges →
      PrefixTransitionCover ys seed l i
        (fun row => terminal16ExactPrefixPossible row.1 b row.2.1=true →
          row∈outputs edge) edge) :
    FilteredNodeCoverage (y::ys) seed l i r s p b (edges.flatMap outputs) := by
  apply prefix_cons_cover_of_edges y ys seed l i r s p edges
    (fun row => terminal16ExactPrefixPossible row.1 b row.2.1=true →
      row∈edges.flatMap outputs) hEdges
  intro edge hEdge row hRow hCheck
  exact List.mem_flatMap.mpr
    ⟨edge,hEdge,hChildren edge hEdge row hRow hCheck⟩

theorem filtered_prepend_from_plain
    (a b : Nat) (ys seed : List Nat) (l i r s p : Nat)
    (output : List EndpointRow)
    (hChild : PlainNodeCoverage ys seed l i r s p output) :
    FilteredPrependCoverage a b ys seed l i r s p
      (output.map (prependEndpoint a)) := by
  intro row hRow _
  exact List.mem_map.mpr ⟨row,hChild row hRow,rfl⟩

theorem filtered_double_prepend_from_plain
    (a z b : Nat) (ys seed : List Nat) (l i r s p : Nat)
    (output : List EndpointRow)
    (hChild : PlainNodeCoverage ys seed l i r s p output) :
    FilteredDoublePrependCoverage a z b ys seed l i r s p
      (output.map (fun row => prependEndpoint a (prependEndpoint z row))) := by
  intro row hRow _
  exact List.mem_map.mpr ⟨row,hChild row hRow,rfl⟩

theorem filtered_prepend_normal
    (a b : Nat) (ys seed : List Nat) (l i r s p : Nat)
    (output : List EndpointRow) (hNormal : b≤a ∧ a≤b+9)
    (hChild : FilteredNodeCoverage ys seed l i r s p (a-b) output) :
    FilteredPrependCoverage a b ys seed l i r s p
      (output.map (prependEndpoint a)) := by
  intro row hRow hCheck
  have hNext : terminal16ExactPrefixPossible row.1 (a-b) row.2.1=true :=
    (exact_possible_normal a b row.2.1 row.1 hNormal).symm.trans hCheck
  exact List.mem_map.mpr ⟨row,hChild row hRow hNext,rfl⟩

theorem filtered_prepend_outside
    (a b : Nat) (ys seed : List Nat) (l i r s p : Nat)
    (hBounds : ¬(b≤a+1 ∧ a≤b+10)) :
    FilteredPrependCoverage a b ys seed l i r s p [] := by
  intro row _ hCheck
  have hFalse : false=true :=
    (exact_possible_outside a b row.2.1 row.1 hBounds).symm.trans hCheck
  cases hFalse

theorem filtered_prepend_deficit_zero
    (a b : Nat) (ys seed : List Nat) (l i s p : Nat)
    (hDeficit : a+1=b) :
    FilteredPrependCoverage a b ys seed l i 0 s p [] := by
  intro row hRow hCheck
  have hReverse : exitCarry row.1.reverse row.2.1=0 :=
    (prefix_member_length_and_reverse_exits ys seed l i 0 s p row hRow).2.1
  have hFalse : false=true :=
    (exact_possible_deficit_zero a b row.2.1 row.1 hDeficit hReverse).symm.trans
      hCheck
  cases hFalse

theorem filtered_double_prepend_excess_low
    (a z b : Nat) (ys seed : List Nat) (l i r s p : Nat)
    (output : List EndpointRow) (ha : a=b+10) (hz : z≤8)
    (hChild : FilteredNodeCoverage ys seed l i r s p (z+1) output) :
    FilteredDoublePrependCoverage a z b ys seed l i r s p
      (output.map (fun row => prependEndpoint a (prependEndpoint z row))) := by
  intro row hRow hCheck
  have hNext : terminal16ExactPrefixPossible row.1 (z+1) row.2.1=true :=
    (exact_possible_excess_low a z b row.2.1 row.1 ha hz).symm.trans hCheck
  exact List.mem_map.mpr ⟨row,hChild row hRow hNext,rfl⟩

theorem filtered_double_prepend_excess_high_one
    (a z b : Nat) (ys seed : List Nat) (l i r s p : Nat)
    (ha : a=b+10) (hz : 8<z) (hCarry : (z+r)/10=1) :
    FilteredDoublePrependCoverage a z b ys seed l i r s p [] := by
  intro row hRow hCheck
  have hReverse : exitCarry row.1.reverse row.2.1=r :=
    (prefix_member_length_and_reverse_exits ys seed l i r s p row hRow).2.1
  have hWhole : exitCarry (z::row.1).reverse row.2.1=1 := by
    calc
      exitCarry (z::row.1).reverse row.2.1 =
          (z+exitCarry row.1.reverse row.2.1)/10 :=
        annotated_exit_reverse_cons z row.1 row.2.1
      _ = (z+r)/10 := by rw [hReverse]
      _ = 1 := hCarry
  have hFalse : false=true :=
    (exact_possible_excess_high_one a z b row.2.1 row.1 ha hz hWhole).symm.trans
      hCheck
  cases hFalse

theorem filtered_prepend_nil
    (a b : Nat) (seed : List Nat) (l i r s p : Nat)
    (output : List EndpointRow)
    (hLeaf : terminal16ExactPrefixPossible [a] b r=true → ([a],r,s)∈output) :
    FilteredPrependCoverage a b [] seed l i r s p output :=
  prefix_nil_cover seed l i r s p
    (fun row => terminal16ExactPrefixPossible (a::row.1) b row.2.1=true →
      prependEndpoint a row∈output) hLeaf

theorem filtered_prepend_cons
    (a y : Nat) (ys seed : List Nat) (l i r s p b : Nat)
    (edges : List PrefixTransition) (outputs : PrefixTransition → List EndpointRow)
    (hEdges : prefixPortTransitions y seed l i r s p=edges)
    (hChildren : ∀ edge, edge∈edges →
      PrefixTransitionCover ys seed l i
        (fun row => terminal16ExactPrefixPossible (a::row.1) b row.2.1=true →
          prependEndpoint a row∈outputs edge) edge) :
    FilteredPrependCoverage a b (y::ys) seed l i r s p
      (edges.flatMap outputs) := by
  apply prefix_cons_cover_of_edges y ys seed l i r s p edges
    (fun row => terminal16ExactPrefixPossible (a::row.1) b row.2.1=true →
      prependEndpoint a row∈edges.flatMap outputs) hEdges
  intro edge hEdge row hRow hCheck
  exact List.mem_flatMap.mpr
    ⟨edge,hEdge,hChildren edge hEdge row hRow hCheck⟩

theorem filtered_roots_union
    (ys seed : List Nat) (l r p b : Nat) (zeroOutput oneOutput : List EndpointRow)
    (hZero : FilteredNodeCoverage ys seed l 0 r 0 p b zeroOutput)
    (hOne : FilteredNodeCoverage ys seed l 0 r 1 (p+1) b oneOutput) :
    FilteredEndpointCoverage ys seed l r p b (zeroOutput++oneOutput) := by
  apply filtered_coverage_of_root_covers ys seed l r p b (zeroOutput++oneOutput)
  · intro row hRow hCheck
    exact List.mem_append.mpr (Or.inl (hZero row hRow hCheck))
  · intro row hRow hCheck
    exact List.mem_append.mpr (Or.inr (hOne row hRow hCheck))

theorem filtered_node_output_transport
    (ys seed : List Nat) (l i r s p b : Nat) (output output' : List EndpointRow)
    (hCover : FilteredNodeCoverage ys seed l i r s p b output)
    (hOutput : output=output') :
    FilteredNodeCoverage ys seed l i r s p b output' := by
  intro row hRow hCheck
  exact Eq.mp (congrArg (fun rows : List EndpointRow => row∈rows) hOutput)
    (hCover row hRow hCheck)

end CarryAnnotatedFilteredDAGCoverage
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.plain_node_nil
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.plain_prepend_child
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.plain_node_cons
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_node_nil
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_node_cons
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_prepend_from_plain
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_double_prepend_from_plain
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_prepend_normal
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_prepend_outside
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_prepend_deficit_zero
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_double_prepend_excess_low
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_double_prepend_excess_high_one
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_prepend_nil
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_prepend_cons
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_roots_union
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedFilteredDAGCoverage.filtered_node_output_transport

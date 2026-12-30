import P196.Certificates.Graphs.BoundedTemplateGraph.Cycles

/-! REPORT_201 Theorem 201.2, with exact elimination of the original
threshold fields: an explicit bounded finite multigraph, complete literal
edge semantics, and same-period nonnegative-walk/checker equivalence. -/

namespace PaperBoundedTemplateGraph

open Agent109 Agent109.Cert PaperInterfaceDictionary

theorem finite_control_graph (b : Nat) :
    (states b).Nodup ∧ (states b).length = 16 * coreCount b ^ 3 ∧
    (edges b).Nodup ∧ (edges b).length ≤ 16 * coreCount b ^ 3 * (b+3)^4 ∧
    (∀ s, s ∈ states b ↔ Vertex b s) ∧
    (∀ e, e ∈ edges b ↔ Edge b e.source e.dest e.trims) ∧
    (∀ e, e ∈ edges b → (gainG e.source e.trims).natAbs ≤ 2*b+2 ∧
      (gainH e.source e.trims).natAbs ≤ 2*b+2) ∧
    (∀ P, (∃ cert : Certificate, check cert = true ∧ cert.P = P ∧ CappedCertificate b cert) ↔
      (∃ W : Walk, ClosedWalk b W ∧ W.P = P ∧ 0 ≤ totalG W ∧ 0 ≤ totalH W)) := by
  refine ⟨states_nodup b,states_length b,edges_nodup b,edges_length_bound b,
    mem_states b,mem_edges b,?_,checked_bounded_iff_closed_walk b⟩
  intro e he
  have hh := (mem_edges b e).mp he
  exact gain_absolute_bounds b _ _ _ hh.1 hh.2.2.1

end PaperBoundedTemplateGraph

#print axioms PaperBoundedTemplateGraph.mem_phases
#print axioms PaperBoundedTemplateGraph.phases_length
#print axioms PaperBoundedTemplateGraph.mem_states
#print axioms PaperBoundedTemplateGraph.states_length
#print axioms PaperBoundedTemplateGraph.states_nodup
#print axioms PaperBoundedTemplateGraph.coreCount_geometric
#print axioms PaperBoundedTemplateGraph.coreCount_quotient
#print axioms PaperBoundedTemplateGraph.finite_state_set
#print axioms PaperBoundedTemplateGraph.raw_target_unique
#print axioms PaperBoundedTemplateGraph.raw_lengths
#print axioms PaperBoundedTemplateGraph.trim_bounds
#print axioms PaperBoundedTemplateGraph.each_trim_bounded
#print axioms PaperBoundedTemplateGraph.gain_bounds
#print axioms PaperBoundedTemplateGraph.gain_absolute_bounds
#print axioms PaperBoundedTemplateGraph.edge_iff_structural
#print axioms PaperBoundedTemplateGraph.localOK_iff_edge_thresholds
#print axioms PaperBoundedTemplateGraph.target_of_raw
#print axioms PaperBoundedTemplateGraph.mem_trimChoices
#print axioms PaperBoundedTemplateGraph.trimChoices_length
#print axioms PaperBoundedTemplateGraph.mem_edges
#print axioms PaperBoundedTemplateGraph.edges_nodup
#print axioms PaperBoundedTemplateGraph.edges_length_bound
#print axioms PaperBoundedTemplateGraph.edge_vertices
#print axioms PaperBoundedTemplateGraph.finite_graph
#print axioms PaperBoundedTemplateGraph.normalized_palindrome_iff
#print axioms PaperBoundedTemplateGraph.edge_normalized_nonpalindrome
#print axioms PaperBoundedTemplateGraph.edge_word_step
#print axioms PaperBoundedTemplateGraph.edge_signed_update
#print axioms PaperBoundedTemplateGraph.edge_ordinary_step
#print axioms PaperBoundedTemplateGraph.edge_ordinary_nonpalindrome
#print axioms PaperBoundedTemplateGraph.checked_closed_walk
#print axioms PaperBoundedTemplateGraph.checked_nonnegative_walk
#print axioms PaperBoundedTemplateGraph.walk_thresholds_iff
#print axioms PaperBoundedTemplateGraph.synthesized_trims
#print axioms PaperBoundedTemplateGraph.synthesized_totals
#print axioms PaperBoundedTemplateGraph.synthesized_accepted_iff
#print axioms PaperBoundedTemplateGraph.graph_walk_reconstruct
#print axioms PaperBoundedTemplateGraph.checked_bounded_iff_closed_walk
#print axioms PaperBoundedTemplateGraph.bounded_acceptance_iff_nonnegative_walk
#print axioms PaperBoundedTemplateGraph.finite_control_graph

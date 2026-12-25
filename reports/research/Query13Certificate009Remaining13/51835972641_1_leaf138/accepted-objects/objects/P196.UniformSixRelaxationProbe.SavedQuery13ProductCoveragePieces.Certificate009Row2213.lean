import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2213. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2213

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2213,by decide⟩ : ProductId)=
    (⟨2213,by decide⟩,⟨210,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2213,by decide⟩ : ParentId)=
    [⟨2779,by decide⟩,⟨2780,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2213,by decide⟩ : ProductId)=
    [⟨2779,by decide⟩,⟨2780,by decide⟩] := rfl

private def boundary99 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary102 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private theorem target_payload_2779 : productPayload (⟨2779,by decide⟩ : ProductId)=
    (⟨2779,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2779 :
    parentHistory (⟨2779,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨99,by decide⟩ : BaseId) := rfl

private theorem target_observation_2779 :
    finalObservation (⟨2779,by decide⟩ : ParentId)=boundaryObservation boundary99 :=
  final_observation_of_lookups _ _ _ target_last_2779 boundary_99

private theorem transition_2779 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary99) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary99)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2780 : productPayload (⟨2780,by decide⟩ : ProductId)=
    (⟨2780,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2780 :
    parentHistory (⟨2780,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨102,by decide⟩ : BaseId) := rfl

private theorem target_observation_2780 :
    finalObservation (⟨2780,by decide⟩ : ParentId)=boundaryObservation boundary102 :=
  final_observation_of_lookups _ _ _ target_last_2780 boundary_102

private theorem transition_2780 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary102) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary102)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2213 : RawRowAt 2213 := by
  change RawRowCertificate (⟨2213,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2213,by decide⟩ : ProductId) (⟨2213,by decide⟩ : ParentId)
    (⟨210,by decide⟩ : PackedState) [⟨2779,by decide⟩,⟨2780,by decide⟩] [⟨2779,by decide⟩,⟨2780,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2779,by decide⟩ : ProductId) (⟨2779,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary99) target_payload_2779
      target_observation_2779 transition_2779)
    (LocalRows.cons (pair_of_lookups (⟨2780,by decide⟩ : ProductId) (⟨2780,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary102) target_payload_2780
      target_observation_2780 transition_2780)
    (LocalRows.nil))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2213.row_at_2213

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2213

import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2191. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2191

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2191,by decide⟩ : ProductId)=
    (⟨2191,by decide⟩,⟨211,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2191,by decide⟩ : ParentId)=
    [⟨2864,by decide⟩,⟨2865,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2191,by decide⟩ : ProductId)=
    [⟨2864,by decide⟩,⟨2865,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary := ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private theorem target_payload_2864 : productPayload (⟨2864,by decide⟩ : ProductId)=
    (⟨2864,by decide⟩,⟨2,by decide⟩) := rfl

private theorem target_last_2864 :
    parentHistory (⟨2864,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2864 :
    finalObservation (⟨2864,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2864 boundary_107

private theorem transition_2864 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨2,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2865 : productPayload (⟨2865,by decide⟩ : ProductId)=
    (⟨2865,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2865 :
    parentHistory (⟨2865,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨108,by decide⟩ : BaseId) := rfl

private theorem target_observation_2865 :
    finalObservation (⟨2865,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_2865 boundary_108

private theorem transition_2865 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2191 : RawRowAt 2191 := by
  change RawRowCertificate (⟨2191,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2191,by decide⟩ : ProductId) (⟨2191,by decide⟩ : ParentId)
    (⟨211,by decide⟩ : PackedState) [⟨2864,by decide⟩,⟨2865,by decide⟩] [⟨2864,by decide⟩,⟨2865,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2864,by decide⟩ : ProductId) (⟨2864,by decide⟩ : ParentId)
      (⟨211,by decide⟩ : PackedState) (⟨2,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2864
      target_observation_2864 transition_2864)
    (LocalRows.cons (pair_of_lookups (⟨2865,by decide⟩ : ProductId) (⟨2865,by decide⟩ : ParentId)
      (⟨211,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_2865
      target_observation_2865 transition_2865)
    (LocalRows.nil))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2191.row_at_2191

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2191

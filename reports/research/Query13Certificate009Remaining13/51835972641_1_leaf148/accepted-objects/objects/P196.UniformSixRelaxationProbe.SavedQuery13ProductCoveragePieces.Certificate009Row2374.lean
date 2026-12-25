import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2374. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2374

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2374,by decide⟩ : ProductId)=
    (⟨2374,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2374,by decide⟩ : ParentId)=
    [⟨2825,by decide⟩,⟨2826,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2374,by decide⟩ : ProductId)=
    [⟨2825,by decide⟩,⟨2826,by decide⟩] := rfl

private def boundary101 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary104 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private theorem target_payload_2825 : productPayload (⟨2825,by decide⟩ : ProductId)=
    (⟨2825,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2825 :
    parentHistory (⟨2825,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨101,by decide⟩ : BaseId) := rfl

private theorem target_observation_2825 :
    finalObservation (⟨2825,by decide⟩ : ParentId)=boundaryObservation boundary101 :=
  final_observation_of_lookups _ _ _ target_last_2825 boundary_101

private theorem transition_2825 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary101) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary101)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2826 : productPayload (⟨2826,by decide⟩ : ProductId)=
    (⟨2826,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2826 :
    parentHistory (⟨2826,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨104,by decide⟩ : BaseId) := rfl

private theorem target_observation_2826 :
    finalObservation (⟨2826,by decide⟩ : ParentId)=boundaryObservation boundary104 :=
  final_observation_of_lookups _ _ _ target_last_2826 boundary_104

private theorem transition_2826 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary104) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary104)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2374 : RawRowAt 2374 := by
  change RawRowCertificate (⟨2374,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2374,by decide⟩ : ProductId) (⟨2374,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2825,by decide⟩,⟨2826,by decide⟩] [⟨2825,by decide⟩,⟨2826,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2825,by decide⟩ : ProductId) (⟨2825,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary101) target_payload_2825
      target_observation_2825 transition_2825)
    (LocalRows.cons (pair_of_lookups (⟨2826,by decide⟩ : ProductId) (⟨2826,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary104) target_payload_2826
      target_observation_2826 transition_2826)
    (LocalRows.nil))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2374.row_at_2374

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2374

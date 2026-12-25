import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2394. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2394

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2394,by decide⟩ : ProductId)=
    (⟨2394,by decide⟩,⟨211,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2394,by decide⟩ : ParentId)=
    [⟨2800,by decide⟩,⟨2801,by decide⟩,⟨2802,by decide⟩,⟨2803,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2394,by decide⟩ : ProductId)=
    [⟨2800,by decide⟩,⟨2801,by decide⟩,⟨2802,by decide⟩,⟨2803,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary := ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary := ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private def boundary110 : Boundary := ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private theorem target_payload_2800 : productPayload (⟨2800,by decide⟩ : ProductId)=
    (⟨2800,by decide⟩,⟨2,by decide⟩) := rfl

private theorem target_last_2800 :
    parentHistory (⟨2800,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2800 :
    finalObservation (⟨2800,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2800 boundary_107

private theorem transition_2800 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨2,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2801 : productPayload (⟨2801,by decide⟩ : ProductId)=
    (⟨2801,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2801 :
    parentHistory (⟨2801,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨108,by decide⟩ : BaseId) := rfl

private theorem target_observation_2801 :
    finalObservation (⟨2801,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_2801 boundary_108

private theorem transition_2801 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2802 : productPayload (⟨2802,by decide⟩ : ProductId)=
    (⟨2802,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2802 :
    parentHistory (⟨2802,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨109,by decide⟩ : BaseId) := rfl

private theorem target_observation_2802 :
    finalObservation (⟨2802,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2802 boundary_109

private theorem transition_2802 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2803 : productPayload (⟨2803,by decide⟩ : ProductId)=
    (⟨2803,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2803 :
    parentHistory (⟨2803,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨110,by decide⟩ : BaseId) := rfl

private theorem target_observation_2803 :
    finalObservation (⟨2803,by decide⟩ : ParentId)=boundaryObservation boundary110 :=
  final_observation_of_lookups _ _ _ target_last_2803 boundary_110

private theorem transition_2803 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary110) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2394 : RawRowAt 2394 := by
  change RawRowCertificate (⟨2394,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2394,by decide⟩ : ProductId) (⟨2394,by decide⟩ : ParentId)
    (⟨211,by decide⟩ : PackedState) [⟨2800,by decide⟩,⟨2801,by decide⟩,⟨2802,by decide⟩,⟨2803,by decide⟩] [⟨2800,by decide⟩,⟨2801,by decide⟩,⟨2802,by decide⟩,⟨2803,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2800,by decide⟩ : ProductId) (⟨2800,by decide⟩ : ParentId)
      (⟨211,by decide⟩ : PackedState) (⟨2,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2800
      target_observation_2800 transition_2800)
    (LocalRows.cons (pair_of_lookups (⟨2801,by decide⟩ : ProductId) (⟨2801,by decide⟩ : ParentId)
      (⟨211,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_2801
      target_observation_2801 transition_2801)
    (LocalRows.cons (pair_of_lookups (⟨2802,by decide⟩ : ProductId) (⟨2802,by decide⟩ : ParentId)
      (⟨211,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2802
      target_observation_2802 transition_2802)
    (LocalRows.cons (pair_of_lookups (⟨2803,by decide⟩ : ProductId) (⟨2803,by decide⟩ : ParentId)
      (⟨211,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110) target_payload_2803
      target_observation_2803 transition_2803)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2394.row_at_2394

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2394

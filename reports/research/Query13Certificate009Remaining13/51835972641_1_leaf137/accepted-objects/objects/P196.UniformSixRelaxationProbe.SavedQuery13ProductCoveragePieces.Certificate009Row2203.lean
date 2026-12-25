import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2203. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2203

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2203,by decide⟩ : ProductId)=
    (⟨2203,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2203,by decide⟩ : ParentId)=
    [⟨2903,by decide⟩,⟨2904,by decide⟩,⟨2905,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2203,by decide⟩ : ProductId)=
    [⟨2903,by decide⟩,⟨2904,by decide⟩,⟨2905,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary := ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary := ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private theorem target_payload_2903 : productPayload (⟨2903,by decide⟩ : ProductId)=
    (⟨2903,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2903 :
    parentHistory (⟨2903,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2903 :
    finalObservation (⟨2903,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2903 boundary_107

private theorem transition_2903 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2904 : productPayload (⟨2904,by decide⟩ : ProductId)=
    (⟨2904,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2904 :
    parentHistory (⟨2904,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨108,by decide⟩ : BaseId) := rfl

private theorem target_observation_2904 :
    finalObservation (⟨2904,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_2904 boundary_108

private theorem transition_2904 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2905 : productPayload (⟨2905,by decide⟩ : ProductId)=
    (⟨2905,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2905 :
    parentHistory (⟨2905,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨109,by decide⟩ : BaseId) := rfl

private theorem target_observation_2905 :
    finalObservation (⟨2905,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2905 boundary_109

private theorem transition_2905 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2203 : RawRowAt 2203 := by
  change RawRowCertificate (⟨2203,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2203,by decide⟩ : ProductId) (⟨2203,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2903,by decide⟩,⟨2904,by decide⟩,⟨2905,by decide⟩] [⟨2903,by decide⟩,⟨2904,by decide⟩,⟨2905,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2903,by decide⟩ : ProductId) (⟨2903,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2903
      target_observation_2903 transition_2903)
    (LocalRows.cons (pair_of_lookups (⟨2904,by decide⟩ : ProductId) (⟨2904,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_2904
      target_observation_2904 transition_2904)
    (LocalRows.cons (pair_of_lookups (⟨2905,by decide⟩ : ProductId) (⟨2905,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2905
      target_observation_2905 transition_2905)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2203.row_at_2203

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2203

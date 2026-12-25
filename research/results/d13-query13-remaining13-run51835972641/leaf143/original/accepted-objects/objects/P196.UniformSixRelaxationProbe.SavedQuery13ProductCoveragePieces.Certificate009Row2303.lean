import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2303. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2303

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2303,by decide⟩ : ProductId)=
    (⟨2303,by decide⟩,⟨210,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2303,by decide⟩ : ParentId)=
    [⟨2644,by decide⟩,⟨2645,by decide⟩,⟨2646,by decide⟩,⟨2647,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2303,by decide⟩ : ProductId)=
    [⟨2644,by decide⟩,⟨2645,by decide⟩,⟨2646,by decide⟩,⟨2647,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary := ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary := ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private def boundary110 : Boundary := ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private theorem target_payload_2644 : productPayload (⟨2644,by decide⟩ : ProductId)=
    (⟨2644,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2644 :
    parentHistory (⟨2644,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2644 :
    finalObservation (⟨2644,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2644 boundary_107

private theorem transition_2644 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2645 : productPayload (⟨2645,by decide⟩ : ProductId)=
    (⟨2645,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2645 :
    parentHistory (⟨2645,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨108,by decide⟩ : BaseId) := rfl

private theorem target_observation_2645 :
    finalObservation (⟨2645,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_2645 boundary_108

private theorem transition_2645 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2646 : productPayload (⟨2646,by decide⟩ : ProductId)=
    (⟨2646,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2646 :
    parentHistory (⟨2646,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨109,by decide⟩ : BaseId) := rfl

private theorem target_observation_2646 :
    finalObservation (⟨2646,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2646 boundary_109

private theorem transition_2646 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2647 : productPayload (⟨2647,by decide⟩ : ProductId)=
    (⟨2647,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2647 :
    parentHistory (⟨2647,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨110,by decide⟩ : BaseId) := rfl

private theorem target_observation_2647 :
    finalObservation (⟨2647,by decide⟩ : ParentId)=boundaryObservation boundary110 :=
  final_observation_of_lookups _ _ _ target_last_2647 boundary_110

private theorem transition_2647 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary110) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2303 : RawRowAt 2303 := by
  change RawRowCertificate (⟨2303,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2303,by decide⟩ : ProductId) (⟨2303,by decide⟩ : ParentId)
    (⟨210,by decide⟩ : PackedState) [⟨2644,by decide⟩,⟨2645,by decide⟩,⟨2646,by decide⟩,⟨2647,by decide⟩] [⟨2644,by decide⟩,⟨2645,by decide⟩,⟨2646,by decide⟩,⟨2647,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2644,by decide⟩ : ProductId) (⟨2644,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2644
      target_observation_2644 transition_2644)
    (LocalRows.cons (pair_of_lookups (⟨2645,by decide⟩ : ProductId) (⟨2645,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_2645
      target_observation_2645 transition_2645)
    (LocalRows.cons (pair_of_lookups (⟨2646,by decide⟩ : ProductId) (⟨2646,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2646
      target_observation_2646 transition_2646)
    (LocalRows.cons (pair_of_lookups (⟨2647,by decide⟩ : ProductId) (⟨2647,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110) target_payload_2647
      target_observation_2647 transition_2647)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2303.row_at_2303

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2303

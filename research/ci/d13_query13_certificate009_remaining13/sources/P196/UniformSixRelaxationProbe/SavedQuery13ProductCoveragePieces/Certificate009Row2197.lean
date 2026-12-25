import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2197. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2197

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2197,by decide⟩ : ProductId)=
    (⟨2197,by decide⟩,⟨210,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2197,by decide⟩ : ParentId)=
    [⟨2882,by decide⟩,⟨2883,by decide⟩,⟨2884,by decide⟩,⟨2885,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2197,by decide⟩ : ProductId)=
    [⟨2882,by decide⟩,⟨2883,by decide⟩,⟨2884,by decide⟩,⟨2885,by decide⟩] := rfl

private def boundary95 : Boundary := ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary99 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary102 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary105 : Boundary := ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private theorem target_payload_2882 : productPayload (⟨2882,by decide⟩ : ProductId)=
    (⟨2882,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2882 :
    parentHistory (⟨2882,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨95,by decide⟩ : BaseId) := rfl

private theorem target_observation_2882 :
    finalObservation (⟨2882,by decide⟩ : ParentId)=boundaryObservation boundary95 :=
  final_observation_of_lookups _ _ _ target_last_2882 boundary_95

private theorem transition_2882 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary95) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary95)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2883 : productPayload (⟨2883,by decide⟩ : ProductId)=
    (⟨2883,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2883 :
    parentHistory (⟨2883,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨99,by decide⟩ : BaseId) := rfl

private theorem target_observation_2883 :
    finalObservation (⟨2883,by decide⟩ : ParentId)=boundaryObservation boundary99 :=
  final_observation_of_lookups _ _ _ target_last_2883 boundary_99

private theorem transition_2883 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary99) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary99)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2884 : productPayload (⟨2884,by decide⟩ : ProductId)=
    (⟨2884,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2884 :
    parentHistory (⟨2884,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨102,by decide⟩ : BaseId) := rfl

private theorem target_observation_2884 :
    finalObservation (⟨2884,by decide⟩ : ParentId)=boundaryObservation boundary102 :=
  final_observation_of_lookups _ _ _ target_last_2884 boundary_102

private theorem transition_2884 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary102) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary102)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2885 : productPayload (⟨2885,by decide⟩ : ProductId)=
    (⟨2885,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2885 :
    parentHistory (⟨2885,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨105,by decide⟩ : BaseId) := rfl

private theorem target_observation_2885 :
    finalObservation (⟨2885,by decide⟩ : ParentId)=boundaryObservation boundary105 :=
  final_observation_of_lookups _ _ _ target_last_2885 boundary_105

private theorem transition_2885 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary105) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary105)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2197 : RawRowAt 2197 := by
  change RawRowCertificate (⟨2197,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2197,by decide⟩ : ProductId) (⟨2197,by decide⟩ : ParentId)
    (⟨210,by decide⟩ : PackedState) [⟨2882,by decide⟩,⟨2883,by decide⟩,⟨2884,by decide⟩,⟨2885,by decide⟩] [⟨2882,by decide⟩,⟨2883,by decide⟩,⟨2884,by decide⟩,⟨2885,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2882,by decide⟩ : ProductId) (⟨2882,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary95) target_payload_2882
      target_observation_2882 transition_2882)
    (LocalRows.cons (pair_of_lookups (⟨2883,by decide⟩ : ProductId) (⟨2883,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary99) target_payload_2883
      target_observation_2883 transition_2883)
    (LocalRows.cons (pair_of_lookups (⟨2884,by decide⟩ : ProductId) (⟨2884,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary102) target_payload_2884
      target_observation_2884 transition_2884)
    (LocalRows.cons (pair_of_lookups (⟨2885,by decide⟩ : ProductId) (⟨2885,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary105) target_payload_2885
      target_observation_2885 transition_2885)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2197.row_at_2197

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2197

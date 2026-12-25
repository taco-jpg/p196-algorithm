import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2177. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2177

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2177,by decide⟩ : ProductId)=
    (⟨2177,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2177,by decide⟩ : ParentId)=
    [⟨2790,by decide⟩,⟨2791,by decide⟩,⟨2793,by decide⟩,⟨2794,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2177,by decide⟩ : ProductId)=
    [⟨2790,by decide⟩,⟨2791,by decide⟩,⟨2793,by decide⟩,⟨2794,by decide⟩] := rfl

private def boundary93 : Boundary := ⟨⟨3,by decide⟩,⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_93 : row (⟨93,by decide⟩ : BaseId)=boundary93 := rfl

private def boundary95 : Boundary := ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary102 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary105 : Boundary := ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private theorem target_payload_2790 : productPayload (⟨2790,by decide⟩ : ProductId)=
    (⟨2790,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2790 :
    parentHistory (⟨2790,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨93,by decide⟩ : BaseId) := rfl

private theorem target_observation_2790 :
    finalObservation (⟨2790,by decide⟩ : ParentId)=boundaryObservation boundary93 :=
  final_observation_of_lookups _ _ _ target_last_2790 boundary_93

private theorem transition_2790 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary93) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary93)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2791 : productPayload (⟨2791,by decide⟩ : ProductId)=
    (⟨2791,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2791 :
    parentHistory (⟨2791,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨95,by decide⟩ : BaseId) := rfl

private theorem target_observation_2791 :
    finalObservation (⟨2791,by decide⟩ : ParentId)=boundaryObservation boundary95 :=
  final_observation_of_lookups _ _ _ target_last_2791 boundary_95

private theorem transition_2791 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary95) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary95)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2793 : productPayload (⟨2793,by decide⟩ : ProductId)=
    (⟨2793,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2793 :
    parentHistory (⟨2793,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨102,by decide⟩ : BaseId) := rfl

private theorem target_observation_2793 :
    finalObservation (⟨2793,by decide⟩ : ParentId)=boundaryObservation boundary102 :=
  final_observation_of_lookups _ _ _ target_last_2793 boundary_102

private theorem transition_2793 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary102) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary102)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2794 : productPayload (⟨2794,by decide⟩ : ProductId)=
    (⟨2794,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2794 :
    parentHistory (⟨2794,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨105,by decide⟩ : BaseId) := rfl

private theorem target_observation_2794 :
    finalObservation (⟨2794,by decide⟩ : ParentId)=boundaryObservation boundary105 :=
  final_observation_of_lookups _ _ _ target_last_2794 boundary_105

private theorem transition_2794 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary105) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary105)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2177 : RawRowAt 2177 := by
  change RawRowCertificate (⟨2177,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2177,by decide⟩ : ProductId) (⟨2177,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2790,by decide⟩,⟨2791,by decide⟩,⟨2793,by decide⟩,⟨2794,by decide⟩] [⟨2790,by decide⟩,⟨2791,by decide⟩,⟨2793,by decide⟩,⟨2794,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2790,by decide⟩ : ProductId) (⟨2790,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary93) target_payload_2790
      target_observation_2790 transition_2790)
    (LocalRows.cons (pair_of_lookups (⟨2791,by decide⟩ : ProductId) (⟨2791,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary95) target_payload_2791
      target_observation_2791 transition_2791)
    (LocalRows.cons (pair_of_lookups (⟨2793,by decide⟩ : ProductId) (⟨2793,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary102) target_payload_2793
      target_observation_2793 transition_2793)
    (LocalRows.cons (pair_of_lookups (⟨2794,by decide⟩ : ProductId) (⟨2794,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105) target_payload_2794
      target_observation_2794 transition_2794)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2177.row_at_2177

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2177

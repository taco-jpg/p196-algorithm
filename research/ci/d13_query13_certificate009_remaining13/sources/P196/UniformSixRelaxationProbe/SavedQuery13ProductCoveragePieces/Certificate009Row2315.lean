import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2315. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2315

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2315,by decide⟩ : ProductId)=
    (⟨2315,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2315,by decide⟩ : ParentId)=
    [⟨2716,by decide⟩,⟨2717,by decide⟩,⟨2718,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2315,by decide⟩ : ProductId)=
    [⟨2716,by decide⟩,⟨2717,by decide⟩,⟨2718,by decide⟩] := rfl

private def boundary99 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary102 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary105 : Boundary := ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private theorem target_payload_2716 : productPayload (⟨2716,by decide⟩ : ProductId)=
    (⟨2716,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2716 :
    parentHistory (⟨2716,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨99,by decide⟩ : BaseId) := rfl

private theorem target_observation_2716 :
    finalObservation (⟨2716,by decide⟩ : ParentId)=boundaryObservation boundary99 :=
  final_observation_of_lookups _ _ _ target_last_2716 boundary_99

private theorem transition_2716 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary99) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary99)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2717 : productPayload (⟨2717,by decide⟩ : ProductId)=
    (⟨2717,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2717 :
    parentHistory (⟨2717,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨102,by decide⟩ : BaseId) := rfl

private theorem target_observation_2717 :
    finalObservation (⟨2717,by decide⟩ : ParentId)=boundaryObservation boundary102 :=
  final_observation_of_lookups _ _ _ target_last_2717 boundary_102

private theorem transition_2717 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary102) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary102)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2718 : productPayload (⟨2718,by decide⟩ : ProductId)=
    (⟨2718,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2718 :
    parentHistory (⟨2718,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨105,by decide⟩ : BaseId) := rfl

private theorem target_observation_2718 :
    finalObservation (⟨2718,by decide⟩ : ParentId)=boundaryObservation boundary105 :=
  final_observation_of_lookups _ _ _ target_last_2718 boundary_105

private theorem transition_2718 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2315 : RawRowAt 2315 := by
  change RawRowCertificate (⟨2315,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2315,by decide⟩ : ProductId) (⟨2315,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2716,by decide⟩,⟨2717,by decide⟩,⟨2718,by decide⟩] [⟨2716,by decide⟩,⟨2717,by decide⟩,⟨2718,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2716,by decide⟩ : ProductId) (⟨2716,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary99) target_payload_2716
      target_observation_2716 transition_2716)
    (LocalRows.cons (pair_of_lookups (⟨2717,by decide⟩ : ProductId) (⟨2717,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary102) target_payload_2717
      target_observation_2717 transition_2717)
    (LocalRows.cons (pair_of_lookups (⟨2718,by decide⟩ : ProductId) (⟨2718,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105) target_payload_2718
      target_observation_2718 transition_2718)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2315.row_at_2315

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2315

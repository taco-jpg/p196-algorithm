import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2354. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2354

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2354,by decide⟩ : ProductId)=
    (⟨2354,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2354,by decide⟩ : ParentId)=
    [⟨2841,by decide⟩,⟨2842,by decide⟩,⟨2843,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2354,by decide⟩ : ProductId)=
    [⟨2841,by decide⟩,⟨2842,by decide⟩,⟨2843,by decide⟩] := rfl

private def boundary99 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary102 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary105 : Boundary := ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private theorem target_payload_2841 : productPayload (⟨2841,by decide⟩ : ProductId)=
    (⟨2841,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2841 :
    parentHistory (⟨2841,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨99,by decide⟩ : BaseId) := rfl

private theorem target_observation_2841 :
    finalObservation (⟨2841,by decide⟩ : ParentId)=boundaryObservation boundary99 :=
  final_observation_of_lookups _ _ _ target_last_2841 boundary_99

private theorem transition_2841 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary99) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary99)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2842 : productPayload (⟨2842,by decide⟩ : ProductId)=
    (⟨2842,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2842 :
    parentHistory (⟨2842,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨102,by decide⟩ : BaseId) := rfl

private theorem target_observation_2842 :
    finalObservation (⟨2842,by decide⟩ : ParentId)=boundaryObservation boundary102 :=
  final_observation_of_lookups _ _ _ target_last_2842 boundary_102

private theorem transition_2842 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary102) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary102)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2843 : productPayload (⟨2843,by decide⟩ : ProductId)=
    (⟨2843,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2843 :
    parentHistory (⟨2843,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨105,by decide⟩ : BaseId) := rfl

private theorem target_observation_2843 :
    finalObservation (⟨2843,by decide⟩ : ParentId)=boundaryObservation boundary105 :=
  final_observation_of_lookups _ _ _ target_last_2843 boundary_105

private theorem transition_2843 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2354 : RawRowAt 2354 := by
  change RawRowCertificate (⟨2354,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2354,by decide⟩ : ProductId) (⟨2354,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2841,by decide⟩,⟨2842,by decide⟩,⟨2843,by decide⟩] [⟨2841,by decide⟩,⟨2842,by decide⟩,⟨2843,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2841,by decide⟩ : ProductId) (⟨2841,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary99) target_payload_2841
      target_observation_2841 transition_2841)
    (LocalRows.cons (pair_of_lookups (⟨2842,by decide⟩ : ProductId) (⟨2842,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary102) target_payload_2842
      target_observation_2842 transition_2842)
    (LocalRows.cons (pair_of_lookups (⟨2843,by decide⟩ : ProductId) (⟨2843,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105) target_payload_2843
      target_observation_2843 transition_2843)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2354.row_at_2354

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2354

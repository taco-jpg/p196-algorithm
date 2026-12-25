import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2389. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2389

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2389,by decide⟩ : ProductId)=
    (⟨2389,by decide⟩,⟨210,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2389,by decide⟩ : ParentId)=
    [⟨2786,by decide⟩,⟨2787,by decide⟩,⟨2788,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2389,by decide⟩ : ProductId)=
    [⟨2786,by decide⟩,⟨2787,by decide⟩,⟨2788,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary := ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary := ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private theorem target_payload_2786 : productPayload (⟨2786,by decide⟩ : ProductId)=
    (⟨2786,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2786 :
    parentHistory (⟨2786,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2786 :
    finalObservation (⟨2786,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2786 boundary_107

private theorem transition_2786 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2787 : productPayload (⟨2787,by decide⟩ : ProductId)=
    (⟨2787,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2787 :
    parentHistory (⟨2787,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨108,by decide⟩ : BaseId) := rfl

private theorem target_observation_2787 :
    finalObservation (⟨2787,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_2787 boundary_108

private theorem transition_2787 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2788 : productPayload (⟨2788,by decide⟩ : ProductId)=
    (⟨2788,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2788 :
    parentHistory (⟨2788,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨109,by decide⟩ : BaseId) := rfl

private theorem target_observation_2788 :
    finalObservation (⟨2788,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2788 boundary_109

private theorem transition_2788 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2389 : RawRowAt 2389 := by
  change RawRowCertificate (⟨2389,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2389,by decide⟩ : ProductId) (⟨2389,by decide⟩ : ParentId)
    (⟨210,by decide⟩ : PackedState) [⟨2786,by decide⟩,⟨2787,by decide⟩,⟨2788,by decide⟩] [⟨2786,by decide⟩,⟨2787,by decide⟩,⟨2788,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2786,by decide⟩ : ProductId) (⟨2786,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2786
      target_observation_2786 transition_2786)
    (LocalRows.cons (pair_of_lookups (⟨2787,by decide⟩ : ProductId) (⟨2787,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_2787
      target_observation_2787 transition_2787)
    (LocalRows.cons (pair_of_lookups (⟨2788,by decide⟩ : ProductId) (⟨2788,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2788
      target_observation_2788 transition_2788)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2389.row_at_2389

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2389

import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2200. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2200

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2200,by decide⟩ : ProductId)=
    (⟨2200,by decide⟩,⟨210,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2200,by decide⟩ : ParentId)=
    [⟨2893,by decide⟩,⟨2894,by decide⟩,⟨2895,by decide⟩,⟨2896,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2200,by decide⟩ : ProductId)=
    [⟨2893,by decide⟩,⟨2894,by decide⟩,⟨2895,by decide⟩,⟨2896,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary := ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary := ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private def boundary110 : Boundary := ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private theorem target_payload_2893 : productPayload (⟨2893,by decide⟩ : ProductId)=
    (⟨2893,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2893 :
    parentHistory (⟨2893,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2893 :
    finalObservation (⟨2893,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2893 boundary_107

private theorem transition_2893 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2894 : productPayload (⟨2894,by decide⟩ : ProductId)=
    (⟨2894,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2894 :
    parentHistory (⟨2894,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨108,by decide⟩ : BaseId) := rfl

private theorem target_observation_2894 :
    finalObservation (⟨2894,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_2894 boundary_108

private theorem transition_2894 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2895 : productPayload (⟨2895,by decide⟩ : ProductId)=
    (⟨2895,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2895 :
    parentHistory (⟨2895,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨109,by decide⟩ : BaseId) := rfl

private theorem target_observation_2895 :
    finalObservation (⟨2895,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2895 boundary_109

private theorem transition_2895 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2896 : productPayload (⟨2896,by decide⟩ : ProductId)=
    (⟨2896,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2896 :
    parentHistory (⟨2896,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨110,by decide⟩ : BaseId) := rfl

private theorem target_observation_2896 :
    finalObservation (⟨2896,by decide⟩ : ParentId)=boundaryObservation boundary110 :=
  final_observation_of_lookups _ _ _ target_last_2896 boundary_110

private theorem transition_2896 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary110) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2200 : RawRowAt 2200 := by
  change RawRowCertificate (⟨2200,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2200,by decide⟩ : ProductId) (⟨2200,by decide⟩ : ParentId)
    (⟨210,by decide⟩ : PackedState) [⟨2893,by decide⟩,⟨2894,by decide⟩,⟨2895,by decide⟩,⟨2896,by decide⟩] [⟨2893,by decide⟩,⟨2894,by decide⟩,⟨2895,by decide⟩,⟨2896,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2893,by decide⟩ : ProductId) (⟨2893,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2893
      target_observation_2893 transition_2893)
    (LocalRows.cons (pair_of_lookups (⟨2894,by decide⟩ : ProductId) (⟨2894,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_2894
      target_observation_2894 transition_2894)
    (LocalRows.cons (pair_of_lookups (⟨2895,by decide⟩ : ProductId) (⟨2895,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2895
      target_observation_2895 transition_2895)
    (LocalRows.cons (pair_of_lookups (⟨2896,by decide⟩ : ProductId) (⟨2896,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110) target_payload_2896
      target_observation_2896 transition_2896)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2200.row_at_2200

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2200

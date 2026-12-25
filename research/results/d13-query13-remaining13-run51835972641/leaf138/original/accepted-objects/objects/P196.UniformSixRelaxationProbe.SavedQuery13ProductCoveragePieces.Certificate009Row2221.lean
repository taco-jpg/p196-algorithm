import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2221. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2221

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2221,by decide⟩ : ProductId)=
    (⟨2221,by decide⟩,⟨210,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2221,by decide⟩ : ParentId)=
    [⟨2804,by decide⟩,⟨2805,by decide⟩,⟨2806,by decide⟩,⟨2807,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2221,by decide⟩ : ProductId)=
    [⟨2804,by decide⟩,⟨2805,by decide⟩,⟨2806,by decide⟩,⟨2807,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary := ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary := ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private def boundary110 : Boundary := ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private theorem target_payload_2804 : productPayload (⟨2804,by decide⟩ : ProductId)=
    (⟨2804,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2804 :
    parentHistory (⟨2804,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2804 :
    finalObservation (⟨2804,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2804 boundary_107

private theorem transition_2804 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2805 : productPayload (⟨2805,by decide⟩ : ProductId)=
    (⟨2805,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2805 :
    parentHistory (⟨2805,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨108,by decide⟩ : BaseId) := rfl

private theorem target_observation_2805 :
    finalObservation (⟨2805,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_2805 boundary_108

private theorem transition_2805 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2806 : productPayload (⟨2806,by decide⟩ : ProductId)=
    (⟨2806,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2806 :
    parentHistory (⟨2806,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨109,by decide⟩ : BaseId) := rfl

private theorem target_observation_2806 :
    finalObservation (⟨2806,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2806 boundary_109

private theorem transition_2806 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2807 : productPayload (⟨2807,by decide⟩ : ProductId)=
    (⟨2807,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2807 :
    parentHistory (⟨2807,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨110,by decide⟩ : BaseId) := rfl

private theorem target_observation_2807 :
    finalObservation (⟨2807,by decide⟩ : ParentId)=boundaryObservation boundary110 :=
  final_observation_of_lookups _ _ _ target_last_2807 boundary_110

private theorem transition_2807 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary110) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2221 : RawRowAt 2221 := by
  change RawRowCertificate (⟨2221,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2221,by decide⟩ : ProductId) (⟨2221,by decide⟩ : ParentId)
    (⟨210,by decide⟩ : PackedState) [⟨2804,by decide⟩,⟨2805,by decide⟩,⟨2806,by decide⟩,⟨2807,by decide⟩] [⟨2804,by decide⟩,⟨2805,by decide⟩,⟨2806,by decide⟩,⟨2807,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2804,by decide⟩ : ProductId) (⟨2804,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2804
      target_observation_2804 transition_2804)
    (LocalRows.cons (pair_of_lookups (⟨2805,by decide⟩ : ProductId) (⟨2805,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_2805
      target_observation_2805 transition_2805)
    (LocalRows.cons (pair_of_lookups (⟨2806,by decide⟩ : ProductId) (⟨2806,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2806
      target_observation_2806 transition_2806)
    (LocalRows.cons (pair_of_lookups (⟨2807,by decide⟩ : ProductId) (⟨2807,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110) target_payload_2807
      target_observation_2807 transition_2807)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2221.row_at_2221

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2221

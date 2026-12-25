import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2214. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2214

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2214,by decide⟩ : ProductId)=
    (⟨2214,by decide⟩,⟨211,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2214,by decide⟩ : ParentId)=
    [⟨2782,by decide⟩,⟨2783,by decide⟩,⟨2784,by decide⟩,⟨2785,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2214,by decide⟩ : ProductId)=
    [⟨2782,by decide⟩,⟨2783,by decide⟩,⟨2784,by decide⟩,⟨2785,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary := ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary := ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private def boundary110 : Boundary := ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private theorem target_payload_2782 : productPayload (⟨2782,by decide⟩ : ProductId)=
    (⟨2782,by decide⟩,⟨2,by decide⟩) := rfl

private theorem target_last_2782 :
    parentHistory (⟨2782,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2782 :
    finalObservation (⟨2782,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2782 boundary_107

private theorem transition_2782 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨2,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2783 : productPayload (⟨2783,by decide⟩ : ProductId)=
    (⟨2783,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2783 :
    parentHistory (⟨2783,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨108,by decide⟩ : BaseId) := rfl

private theorem target_observation_2783 :
    finalObservation (⟨2783,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_2783 boundary_108

private theorem transition_2783 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2784 : productPayload (⟨2784,by decide⟩ : ProductId)=
    (⟨2784,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2784 :
    parentHistory (⟨2784,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨109,by decide⟩ : BaseId) := rfl

private theorem target_observation_2784 :
    finalObservation (⟨2784,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2784 boundary_109

private theorem transition_2784 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2785 : productPayload (⟨2785,by decide⟩ : ProductId)=
    (⟨2785,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2785 :
    parentHistory (⟨2785,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨110,by decide⟩ : BaseId) := rfl

private theorem target_observation_2785 :
    finalObservation (⟨2785,by decide⟩ : ParentId)=boundaryObservation boundary110 :=
  final_observation_of_lookups _ _ _ target_last_2785 boundary_110

private theorem transition_2785 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary110) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2214 : RawRowAt 2214 := by
  change RawRowCertificate (⟨2214,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2214,by decide⟩ : ProductId) (⟨2214,by decide⟩ : ParentId)
    (⟨211,by decide⟩ : PackedState) [⟨2782,by decide⟩,⟨2783,by decide⟩,⟨2784,by decide⟩,⟨2785,by decide⟩] [⟨2782,by decide⟩,⟨2783,by decide⟩,⟨2784,by decide⟩,⟨2785,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2782,by decide⟩ : ProductId) (⟨2782,by decide⟩ : ParentId)
      (⟨211,by decide⟩ : PackedState) (⟨2,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2782
      target_observation_2782 transition_2782)
    (LocalRows.cons (pair_of_lookups (⟨2783,by decide⟩ : ProductId) (⟨2783,by decide⟩ : ParentId)
      (⟨211,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_2783
      target_observation_2783 transition_2783)
    (LocalRows.cons (pair_of_lookups (⟨2784,by decide⟩ : ProductId) (⟨2784,by decide⟩ : ParentId)
      (⟨211,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2784
      target_observation_2784 transition_2784)
    (LocalRows.cons (pair_of_lookups (⟨2785,by decide⟩ : ProductId) (⟨2785,by decide⟩ : ParentId)
      (⟨211,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110) target_payload_2785
      target_observation_2785 transition_2785)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2214.row_at_2214

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2214

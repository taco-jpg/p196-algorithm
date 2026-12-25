import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2275. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2275

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2275,by decide⟩ : ProductId)=
    (⟨2275,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2275,by decide⟩ : ParentId)=
    [⟨2850,by decide⟩,⟨2851,by decide⟩,⟨2852,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2275,by decide⟩ : ProductId)=
    [⟨2850,by decide⟩,⟨2851,by decide⟩,⟨2852,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary := ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary := ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private theorem target_payload_2850 : productPayload (⟨2850,by decide⟩ : ProductId)=
    (⟨2850,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2850 :
    parentHistory (⟨2850,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2850 :
    finalObservation (⟨2850,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2850 boundary_107

private theorem transition_2850 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2851 : productPayload (⟨2851,by decide⟩ : ProductId)=
    (⟨2851,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2851 :
    parentHistory (⟨2851,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨108,by decide⟩ : BaseId) := rfl

private theorem target_observation_2851 :
    finalObservation (⟨2851,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_2851 boundary_108

private theorem transition_2851 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2852 : productPayload (⟨2852,by decide⟩ : ProductId)=
    (⟨2852,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2852 :
    parentHistory (⟨2852,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨109,by decide⟩ : BaseId) := rfl

private theorem target_observation_2852 :
    finalObservation (⟨2852,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2852 boundary_109

private theorem transition_2852 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2275 : RawRowAt 2275 := by
  change RawRowCertificate (⟨2275,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2275,by decide⟩ : ProductId) (⟨2275,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2850,by decide⟩,⟨2851,by decide⟩,⟨2852,by decide⟩] [⟨2850,by decide⟩,⟨2851,by decide⟩,⟨2852,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2850,by decide⟩ : ProductId) (⟨2850,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2850
      target_observation_2850 transition_2850)
    (LocalRows.cons (pair_of_lookups (⟨2851,by decide⟩ : ProductId) (⟨2851,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_2851
      target_observation_2851 transition_2851)
    (LocalRows.cons (pair_of_lookups (⟨2852,by decide⟩ : ProductId) (⟨2852,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2852
      target_observation_2852 transition_2852)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2275.row_at_2275

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2275

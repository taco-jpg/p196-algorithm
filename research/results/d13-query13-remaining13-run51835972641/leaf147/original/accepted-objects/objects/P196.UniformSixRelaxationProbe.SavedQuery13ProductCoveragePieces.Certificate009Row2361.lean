import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2361. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2361

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2361,by decide⟩ : ProductId)=
    (⟨2361,by decide⟩,⟨210,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2361,by decide⟩ : ParentId)=
    [⟨2775,by decide⟩,⟨2776,by decide⟩,⟨2777,by decide⟩,⟨2778,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2361,by decide⟩ : ProductId)=
    [⟨2775,by decide⟩,⟨2776,by decide⟩,⟨2777,by decide⟩,⟨2778,by decide⟩] := rfl

private def boundary95 : Boundary := ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary99 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary102 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary105 : Boundary := ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private theorem target_payload_2775 : productPayload (⟨2775,by decide⟩ : ProductId)=
    (⟨2775,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2775 :
    parentHistory (⟨2775,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨95,by decide⟩ : BaseId) := rfl

private theorem target_observation_2775 :
    finalObservation (⟨2775,by decide⟩ : ParentId)=boundaryObservation boundary95 :=
  final_observation_of_lookups _ _ _ target_last_2775 boundary_95

private theorem transition_2775 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary95) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary95)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2776 : productPayload (⟨2776,by decide⟩ : ProductId)=
    (⟨2776,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2776 :
    parentHistory (⟨2776,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨99,by decide⟩ : BaseId) := rfl

private theorem target_observation_2776 :
    finalObservation (⟨2776,by decide⟩ : ParentId)=boundaryObservation boundary99 :=
  final_observation_of_lookups _ _ _ target_last_2776 boundary_99

private theorem transition_2776 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary99) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary99)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2777 : productPayload (⟨2777,by decide⟩ : ProductId)=
    (⟨2777,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2777 :
    parentHistory (⟨2777,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨102,by decide⟩ : BaseId) := rfl

private theorem target_observation_2777 :
    finalObservation (⟨2777,by decide⟩ : ParentId)=boundaryObservation boundary102 :=
  final_observation_of_lookups _ _ _ target_last_2777 boundary_102

private theorem transition_2777 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary102) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary102)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2778 : productPayload (⟨2778,by decide⟩ : ProductId)=
    (⟨2778,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2778 :
    parentHistory (⟨2778,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨105,by decide⟩ : BaseId) := rfl

private theorem target_observation_2778 :
    finalObservation (⟨2778,by decide⟩ : ParentId)=boundaryObservation boundary105 :=
  final_observation_of_lookups _ _ _ target_last_2778 boundary_105

private theorem transition_2778 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary105) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary105)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2361 : RawRowAt 2361 := by
  change RawRowCertificate (⟨2361,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2361,by decide⟩ : ProductId) (⟨2361,by decide⟩ : ParentId)
    (⟨210,by decide⟩ : PackedState) [⟨2775,by decide⟩,⟨2776,by decide⟩,⟨2777,by decide⟩,⟨2778,by decide⟩] [⟨2775,by decide⟩,⟨2776,by decide⟩,⟨2777,by decide⟩,⟨2778,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2775,by decide⟩ : ProductId) (⟨2775,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary95) target_payload_2775
      target_observation_2775 transition_2775)
    (LocalRows.cons (pair_of_lookups (⟨2776,by decide⟩ : ProductId) (⟨2776,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary99) target_payload_2776
      target_observation_2776 transition_2776)
    (LocalRows.cons (pair_of_lookups (⟨2777,by decide⟩ : ProductId) (⟨2777,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary102) target_payload_2777
      target_observation_2777 transition_2777)
    (LocalRows.cons (pair_of_lookups (⟨2778,by decide⟩ : ProductId) (⟨2778,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary105) target_payload_2778
      target_observation_2778 transition_2778)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2361.row_at_2361

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2361

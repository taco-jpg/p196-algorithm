import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2201. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2201

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2201,by decide⟩ : ProductId)=
    (⟨2201,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2201,by decide⟩ : ParentId)=
    [⟨2897,by decide⟩,⟨2898,by decide⟩,⟨2899,by decide⟩,⟨2900,by decide⟩,⟨2901,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2201,by decide⟩ : ProductId)=
    [⟨2897,by decide⟩,⟨2898,by decide⟩,⟨2899,by decide⟩,⟨2900,by decide⟩,⟨2901,by decide⟩] := rfl

private def boundary93 : Boundary := ⟨⟨3,by decide⟩,⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_93 : row (⟨93,by decide⟩ : BaseId)=boundary93 := rfl

private def boundary95 : Boundary := ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary99 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary102 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary105 : Boundary := ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private theorem target_payload_2897 : productPayload (⟨2897,by decide⟩ : ProductId)=
    (⟨2897,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2897 :
    parentHistory (⟨2897,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨93,by decide⟩ : BaseId) := rfl

private theorem target_observation_2897 :
    finalObservation (⟨2897,by decide⟩ : ParentId)=boundaryObservation boundary93 :=
  final_observation_of_lookups _ _ _ target_last_2897 boundary_93

private theorem transition_2897 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary93) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary93)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2898 : productPayload (⟨2898,by decide⟩ : ProductId)=
    (⟨2898,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2898 :
    parentHistory (⟨2898,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨95,by decide⟩ : BaseId) := rfl

private theorem target_observation_2898 :
    finalObservation (⟨2898,by decide⟩ : ParentId)=boundaryObservation boundary95 :=
  final_observation_of_lookups _ _ _ target_last_2898 boundary_95

private theorem transition_2898 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary95) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary95)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2899 : productPayload (⟨2899,by decide⟩ : ProductId)=
    (⟨2899,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2899 :
    parentHistory (⟨2899,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨99,by decide⟩ : BaseId) := rfl

private theorem target_observation_2899 :
    finalObservation (⟨2899,by decide⟩ : ParentId)=boundaryObservation boundary99 :=
  final_observation_of_lookups _ _ _ target_last_2899 boundary_99

private theorem transition_2899 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary99) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary99)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2900 : productPayload (⟨2900,by decide⟩ : ProductId)=
    (⟨2900,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2900 :
    parentHistory (⟨2900,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨102,by decide⟩ : BaseId) := rfl

private theorem target_observation_2900 :
    finalObservation (⟨2900,by decide⟩ : ParentId)=boundaryObservation boundary102 :=
  final_observation_of_lookups _ _ _ target_last_2900 boundary_102

private theorem transition_2900 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary102) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary102)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2901 : productPayload (⟨2901,by decide⟩ : ProductId)=
    (⟨2901,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2901 :
    parentHistory (⟨2901,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨105,by decide⟩ : BaseId) := rfl

private theorem target_observation_2901 :
    finalObservation (⟨2901,by decide⟩ : ParentId)=boundaryObservation boundary105 :=
  final_observation_of_lookups _ _ _ target_last_2901 boundary_105

private theorem transition_2901 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary105) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary105)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2201 : RawRowAt 2201 := by
  change RawRowCertificate (⟨2201,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2201,by decide⟩ : ProductId) (⟨2201,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2897,by decide⟩,⟨2898,by decide⟩,⟨2899,by decide⟩,⟨2900,by decide⟩,⟨2901,by decide⟩] [⟨2897,by decide⟩,⟨2898,by decide⟩,⟨2899,by decide⟩,⟨2900,by decide⟩,⟨2901,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2897,by decide⟩ : ProductId) (⟨2897,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary93) target_payload_2897
      target_observation_2897 transition_2897)
    (LocalRows.cons (pair_of_lookups (⟨2898,by decide⟩ : ProductId) (⟨2898,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary95) target_payload_2898
      target_observation_2898 transition_2898)
    (LocalRows.cons (pair_of_lookups (⟨2899,by decide⟩ : ProductId) (⟨2899,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary99) target_payload_2899
      target_observation_2899 transition_2899)
    (LocalRows.cons (pair_of_lookups (⟨2900,by decide⟩ : ProductId) (⟨2900,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary102) target_payload_2900
      target_observation_2900 transition_2900)
    (LocalRows.cons (pair_of_lookups (⟨2901,by decide⟩ : ProductId) (⟨2901,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105) target_payload_2901
      target_observation_2901 transition_2901)
    (LocalRows.nil)))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2201.row_at_2201

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2201

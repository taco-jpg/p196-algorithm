import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2319. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2319

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2319,by decide⟩ : ProductId)=
    (⟨2319,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2319,by decide⟩ : ParentId)=
    [⟨2757,by decide⟩,⟨2758,by decide⟩,⟨2759,by decide⟩,⟨2760,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2319,by decide⟩ : ProductId)=
    [⟨2757,by decide⟩,⟨2758,by decide⟩,⟨2759,by decide⟩,⟨2760,by decide⟩] := rfl

private def boundary96 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary98 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary103 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private theorem target_payload_2757 : productPayload (⟨2757,by decide⟩ : ProductId)=
    (⟨2757,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2757 :
    parentHistory (⟨2757,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨96,by decide⟩ : BaseId) := rfl

private theorem target_observation_2757 :
    finalObservation (⟨2757,by decide⟩ : ParentId)=boundaryObservation boundary96 :=
  final_observation_of_lookups _ _ _ target_last_2757 boundary_96

private theorem transition_2757 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary96) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary96)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2758 : productPayload (⟨2758,by decide⟩ : ProductId)=
    (⟨2758,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2758 :
    parentHistory (⟨2758,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨98,by decide⟩ : BaseId) := rfl

private theorem target_observation_2758 :
    finalObservation (⟨2758,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_2758 boundary_98

private theorem transition_2758 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2759 : productPayload (⟨2759,by decide⟩ : ProductId)=
    (⟨2759,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2759 :
    parentHistory (⟨2759,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨100,by decide⟩ : BaseId) := rfl

private theorem target_observation_2759 :
    finalObservation (⟨2759,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_2759 boundary_100

private theorem transition_2759 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2760 : productPayload (⟨2760,by decide⟩ : ProductId)=
    (⟨2760,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2760 :
    parentHistory (⟨2760,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨103,by decide⟩ : BaseId) := rfl

private theorem target_observation_2760 :
    finalObservation (⟨2760,by decide⟩ : ParentId)=boundaryObservation boundary103 :=
  final_observation_of_lookups _ _ _ target_last_2760 boundary_103

private theorem transition_2760 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2319 : RawRowAt 2319 := by
  change RawRowCertificate (⟨2319,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2319,by decide⟩ : ProductId) (⟨2319,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2757,by decide⟩,⟨2758,by decide⟩,⟨2759,by decide⟩,⟨2760,by decide⟩] [⟨2757,by decide⟩,⟨2758,by decide⟩,⟨2759,by decide⟩,⟨2760,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2757,by decide⟩ : ProductId) (⟨2757,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary96) target_payload_2757
      target_observation_2757 transition_2757)
    (LocalRows.cons (pair_of_lookups (⟨2758,by decide⟩ : ProductId) (⟨2758,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_2758
      target_observation_2758 transition_2758)
    (LocalRows.cons (pair_of_lookups (⟨2759,by decide⟩ : ProductId) (⟨2759,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_2759
      target_observation_2759 transition_2759)
    (LocalRows.cons (pair_of_lookups (⟨2760,by decide⟩ : ProductId) (⟨2760,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary103) target_payload_2760
      target_observation_2760 transition_2760)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2319.row_at_2319

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2319

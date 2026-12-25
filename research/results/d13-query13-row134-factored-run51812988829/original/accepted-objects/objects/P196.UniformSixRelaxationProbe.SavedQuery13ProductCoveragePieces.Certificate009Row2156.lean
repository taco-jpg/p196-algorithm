import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2156. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2156

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2156,by decide⟩ : ProductId)=
    (⟨2156,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2156,by decide⟩ : ParentId)=
    [⟨2817,by decide⟩,⟨2818,by decide⟩,⟨2819,by decide⟩,⟨2820,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2156,by decide⟩ : ProductId)=
    [⟨2817,by decide⟩,⟨2818,by decide⟩,⟨2819,by decide⟩,⟨2820,by decide⟩] := rfl

private def boundary96 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary98 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary103 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private theorem target_payload_2817 : productPayload (⟨2817,by decide⟩ : ProductId)=
    (⟨2817,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2817 :
    parentHistory (⟨2817,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨96,by decide⟩ : BaseId) := rfl

private theorem target_observation_2817 :
    finalObservation (⟨2817,by decide⟩ : ParentId)=boundaryObservation boundary96 :=
  final_observation_of_lookups _ _ _ target_last_2817 boundary_96

private theorem transition_2817 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary96) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary96)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2818 : productPayload (⟨2818,by decide⟩ : ProductId)=
    (⟨2818,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2818 :
    parentHistory (⟨2818,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨98,by decide⟩ : BaseId) := rfl

private theorem target_observation_2818 :
    finalObservation (⟨2818,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_2818 boundary_98

private theorem transition_2818 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary98)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2819 : productPayload (⟨2819,by decide⟩ : ProductId)=
    (⟨2819,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2819 :
    parentHistory (⟨2819,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨100,by decide⟩ : BaseId) := rfl

private theorem target_observation_2819 :
    finalObservation (⟨2819,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_2819 boundary_100

private theorem transition_2819 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary100)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2820 : productPayload (⟨2820,by decide⟩ : ProductId)=
    (⟨2820,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2820 :
    parentHistory (⟨2820,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨103,by decide⟩ : BaseId) := rfl

private theorem target_observation_2820 :
    finalObservation (⟨2820,by decide⟩ : ParentId)=boundaryObservation boundary103 :=
  final_observation_of_lookups _ _ _ target_last_2820 boundary_103

private theorem transition_2820 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary103) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary103)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2156 : RawRowAt 2156 := by
  change RawRowCertificate (⟨2156,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2156,by decide⟩ : ProductId) (⟨2156,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2817,by decide⟩,⟨2818,by decide⟩,⟨2819,by decide⟩,⟨2820,by decide⟩] [⟨2817,by decide⟩,⟨2818,by decide⟩,⟨2819,by decide⟩,⟨2820,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2817,by decide⟩ : ProductId) (⟨2817,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary96) target_payload_2817
      target_observation_2817 transition_2817)
    (LocalRows.cons (pair_of_lookups (⟨2818,by decide⟩ : ProductId) (⟨2818,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_2818
      target_observation_2818 transition_2818)
    (LocalRows.cons (pair_of_lookups (⟨2819,by decide⟩ : ProductId) (⟨2819,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_2819
      target_observation_2819 transition_2819)
    (LocalRows.cons (pair_of_lookups (⟨2820,by decide⟩ : ProductId) (⟨2820,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary103) target_payload_2820
      target_observation_2820 transition_2820)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2156.row_at_2156

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2156

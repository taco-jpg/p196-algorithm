import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2205. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2205

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2205,by decide⟩ : ProductId)=
    (⟨2205,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2205,by decide⟩ : ParentId)=
    [⟨2736,by decide⟩,⟨2737,by decide⟩,⟨2738,by decide⟩,⟨2739,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2205,by decide⟩ : ProductId)=
    [⟨2736,by decide⟩,⟨2737,by decide⟩,⟨2738,by decide⟩,⟨2739,by decide⟩] := rfl

private def boundary96 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary98 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary103 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private theorem target_payload_2736 : productPayload (⟨2736,by decide⟩ : ProductId)=
    (⟨2736,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2736 :
    parentHistory (⟨2736,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨96,by decide⟩ : BaseId) := rfl

private theorem target_observation_2736 :
    finalObservation (⟨2736,by decide⟩ : ParentId)=boundaryObservation boundary96 :=
  final_observation_of_lookups _ _ _ target_last_2736 boundary_96

private theorem transition_2736 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary96) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary96)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2737 : productPayload (⟨2737,by decide⟩ : ProductId)=
    (⟨2737,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2737 :
    parentHistory (⟨2737,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨98,by decide⟩ : BaseId) := rfl

private theorem target_observation_2737 :
    finalObservation (⟨2737,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_2737 boundary_98

private theorem transition_2737 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2738 : productPayload (⟨2738,by decide⟩ : ProductId)=
    (⟨2738,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2738 :
    parentHistory (⟨2738,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨100,by decide⟩ : BaseId) := rfl

private theorem target_observation_2738 :
    finalObservation (⟨2738,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_2738 boundary_100

private theorem transition_2738 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2739 : productPayload (⟨2739,by decide⟩ : ProductId)=
    (⟨2739,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2739 :
    parentHistory (⟨2739,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨103,by decide⟩ : BaseId) := rfl

private theorem target_observation_2739 :
    finalObservation (⟨2739,by decide⟩ : ParentId)=boundaryObservation boundary103 :=
  final_observation_of_lookups _ _ _ target_last_2739 boundary_103

private theorem transition_2739 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2205 : RawRowAt 2205 := by
  change RawRowCertificate (⟨2205,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2205,by decide⟩ : ProductId) (⟨2205,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2736,by decide⟩,⟨2737,by decide⟩,⟨2738,by decide⟩,⟨2739,by decide⟩] [⟨2736,by decide⟩,⟨2737,by decide⟩,⟨2738,by decide⟩,⟨2739,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2736,by decide⟩ : ProductId) (⟨2736,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary96) target_payload_2736
      target_observation_2736 transition_2736)
    (LocalRows.cons (pair_of_lookups (⟨2737,by decide⟩ : ProductId) (⟨2737,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_2737
      target_observation_2737 transition_2737)
    (LocalRows.cons (pair_of_lookups (⟨2738,by decide⟩ : ProductId) (⟨2738,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_2738
      target_observation_2738 transition_2738)
    (LocalRows.cons (pair_of_lookups (⟨2739,by decide⟩ : ProductId) (⟨2739,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary103) target_payload_2739
      target_observation_2739 transition_2739)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2205.row_at_2205

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2205

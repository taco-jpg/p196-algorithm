import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2296. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2296

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2296,by decide⟩ : ProductId)=
    (⟨2296,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2296,by decide⟩ : ParentId)=
    [⟨2550,by decide⟩,⟨2551,by decide⟩,⟨2552,by decide⟩,⟨2553,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2296,by decide⟩ : ProductId)=
    [⟨2550,by decide⟩,⟨2551,by decide⟩,⟨2552,by decide⟩,⟨2553,by decide⟩] := rfl

private def boundary96 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary98 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary103 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private theorem target_payload_2550 : productPayload (⟨2550,by decide⟩ : ProductId)=
    (⟨2550,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2550 :
    parentHistory (⟨2550,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨96,by decide⟩ : BaseId) := rfl

private theorem target_observation_2550 :
    finalObservation (⟨2550,by decide⟩ : ParentId)=boundaryObservation boundary96 :=
  final_observation_of_lookups _ _ _ target_last_2550 boundary_96

private theorem transition_2550 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary96) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary96)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2551 : productPayload (⟨2551,by decide⟩ : ProductId)=
    (⟨2551,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2551 :
    parentHistory (⟨2551,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨98,by decide⟩ : BaseId) := rfl

private theorem target_observation_2551 :
    finalObservation (⟨2551,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_2551 boundary_98

private theorem transition_2551 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2552 : productPayload (⟨2552,by decide⟩ : ProductId)=
    (⟨2552,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2552 :
    parentHistory (⟨2552,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨100,by decide⟩ : BaseId) := rfl

private theorem target_observation_2552 :
    finalObservation (⟨2552,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_2552 boundary_100

private theorem transition_2552 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2553 : productPayload (⟨2553,by decide⟩ : ProductId)=
    (⟨2553,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2553 :
    parentHistory (⟨2553,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨103,by decide⟩ : BaseId) := rfl

private theorem target_observation_2553 :
    finalObservation (⟨2553,by decide⟩ : ParentId)=boundaryObservation boundary103 :=
  final_observation_of_lookups _ _ _ target_last_2553 boundary_103

private theorem transition_2553 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2296 : RawRowAt 2296 := by
  change RawRowCertificate (⟨2296,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2296,by decide⟩ : ProductId) (⟨2296,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2550,by decide⟩,⟨2551,by decide⟩,⟨2552,by decide⟩,⟨2553,by decide⟩] [⟨2550,by decide⟩,⟨2551,by decide⟩,⟨2552,by decide⟩,⟨2553,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2550,by decide⟩ : ProductId) (⟨2550,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary96) target_payload_2550
      target_observation_2550 transition_2550)
    (LocalRows.cons (pair_of_lookups (⟨2551,by decide⟩ : ProductId) (⟨2551,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_2551
      target_observation_2551 transition_2551)
    (LocalRows.cons (pair_of_lookups (⟨2552,by decide⟩ : ProductId) (⟨2552,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_2552
      target_observation_2552 transition_2552)
    (LocalRows.cons (pair_of_lookups (⟨2553,by decide⟩ : ProductId) (⟨2553,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary103) target_payload_2553
      target_observation_2553 transition_2553)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2296.row_at_2296

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2296

import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2295. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2295

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2295,by decide⟩ : ProductId)=
    (⟨2295,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2295,by decide⟩ : ParentId)=
    [⟨2546,by decide⟩,⟨2547,by decide⟩,⟨2548,by decide⟩,⟨2549,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2295,by decide⟩ : ProductId)=
    [⟨2546,by decide⟩,⟨2547,by decide⟩,⟨2548,by decide⟩,⟨2549,by decide⟩] := rfl

private def boundary96 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary98 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary103 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private theorem target_payload_2546 : productPayload (⟨2546,by decide⟩ : ProductId)=
    (⟨2546,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2546 :
    parentHistory (⟨2546,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨96,by decide⟩ : BaseId) := rfl

private theorem target_observation_2546 :
    finalObservation (⟨2546,by decide⟩ : ParentId)=boundaryObservation boundary96 :=
  final_observation_of_lookups _ _ _ target_last_2546 boundary_96

private theorem transition_2546 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary96) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary96)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2547 : productPayload (⟨2547,by decide⟩ : ProductId)=
    (⟨2547,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2547 :
    parentHistory (⟨2547,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨98,by decide⟩ : BaseId) := rfl

private theorem target_observation_2547 :
    finalObservation (⟨2547,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_2547 boundary_98

private theorem transition_2547 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2548 : productPayload (⟨2548,by decide⟩ : ProductId)=
    (⟨2548,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2548 :
    parentHistory (⟨2548,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨100,by decide⟩ : BaseId) := rfl

private theorem target_observation_2548 :
    finalObservation (⟨2548,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_2548 boundary_100

private theorem transition_2548 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2549 : productPayload (⟨2549,by decide⟩ : ProductId)=
    (⟨2549,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2549 :
    parentHistory (⟨2549,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨103,by decide⟩ : BaseId) := rfl

private theorem target_observation_2549 :
    finalObservation (⟨2549,by decide⟩ : ParentId)=boundaryObservation boundary103 :=
  final_observation_of_lookups _ _ _ target_last_2549 boundary_103

private theorem transition_2549 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2295 : RawRowAt 2295 := by
  change RawRowCertificate (⟨2295,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2295,by decide⟩ : ProductId) (⟨2295,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2546,by decide⟩,⟨2547,by decide⟩,⟨2548,by decide⟩,⟨2549,by decide⟩] [⟨2546,by decide⟩,⟨2547,by decide⟩,⟨2548,by decide⟩,⟨2549,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2546,by decide⟩ : ProductId) (⟨2546,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary96) target_payload_2546
      target_observation_2546 transition_2546)
    (LocalRows.cons (pair_of_lookups (⟨2547,by decide⟩ : ProductId) (⟨2547,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_2547
      target_observation_2547 transition_2547)
    (LocalRows.cons (pair_of_lookups (⟨2548,by decide⟩ : ProductId) (⟨2548,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_2548
      target_observation_2548 transition_2548)
    (LocalRows.cons (pair_of_lookups (⟨2549,by decide⟩ : ProductId) (⟨2549,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary103) target_payload_2549
      target_observation_2549 transition_2549)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2295.row_at_2295

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2295

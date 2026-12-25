import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2318. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2318

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2318,by decide⟩ : ProductId)=
    (⟨2318,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2318,by decide⟩ : ParentId)=
    [⟨2753,by decide⟩,⟨2754,by decide⟩,⟨2755,by decide⟩,⟨2756,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2318,by decide⟩ : ProductId)=
    [⟨2753,by decide⟩,⟨2754,by decide⟩,⟨2755,by decide⟩,⟨2756,by decide⟩] := rfl

private def boundary96 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary98 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary103 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private theorem target_payload_2753 : productPayload (⟨2753,by decide⟩ : ProductId)=
    (⟨2753,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2753 :
    parentHistory (⟨2753,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨96,by decide⟩ : BaseId) := rfl

private theorem target_observation_2753 :
    finalObservation (⟨2753,by decide⟩ : ParentId)=boundaryObservation boundary96 :=
  final_observation_of_lookups _ _ _ target_last_2753 boundary_96

private theorem transition_2753 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary96) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary96)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2754 : productPayload (⟨2754,by decide⟩ : ProductId)=
    (⟨2754,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2754 :
    parentHistory (⟨2754,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨98,by decide⟩ : BaseId) := rfl

private theorem target_observation_2754 :
    finalObservation (⟨2754,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_2754 boundary_98

private theorem transition_2754 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2755 : productPayload (⟨2755,by decide⟩ : ProductId)=
    (⟨2755,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2755 :
    parentHistory (⟨2755,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨100,by decide⟩ : BaseId) := rfl

private theorem target_observation_2755 :
    finalObservation (⟨2755,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_2755 boundary_100

private theorem transition_2755 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2756 : productPayload (⟨2756,by decide⟩ : ProductId)=
    (⟨2756,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2756 :
    parentHistory (⟨2756,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨103,by decide⟩ : BaseId) := rfl

private theorem target_observation_2756 :
    finalObservation (⟨2756,by decide⟩ : ParentId)=boundaryObservation boundary103 :=
  final_observation_of_lookups _ _ _ target_last_2756 boundary_103

private theorem transition_2756 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2318 : RawRowAt 2318 := by
  change RawRowCertificate (⟨2318,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2318,by decide⟩ : ProductId) (⟨2318,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2753,by decide⟩,⟨2754,by decide⟩,⟨2755,by decide⟩,⟨2756,by decide⟩] [⟨2753,by decide⟩,⟨2754,by decide⟩,⟨2755,by decide⟩,⟨2756,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2753,by decide⟩ : ProductId) (⟨2753,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary96) target_payload_2753
      target_observation_2753 transition_2753)
    (LocalRows.cons (pair_of_lookups (⟨2754,by decide⟩ : ProductId) (⟨2754,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_2754
      target_observation_2754 transition_2754)
    (LocalRows.cons (pair_of_lookups (⟨2755,by decide⟩ : ProductId) (⟨2755,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_2755
      target_observation_2755 transition_2755)
    (LocalRows.cons (pair_of_lookups (⟨2756,by decide⟩ : ProductId) (⟨2756,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary103) target_payload_2756
      target_observation_2756 transition_2756)
    (LocalRows.nil))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2318.row_at_2318

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2318

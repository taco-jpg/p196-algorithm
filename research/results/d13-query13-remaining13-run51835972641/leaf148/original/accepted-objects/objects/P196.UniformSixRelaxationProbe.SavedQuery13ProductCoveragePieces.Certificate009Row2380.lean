import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2380. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2380

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2380,by decide⟩ : ProductId)=
    (⟨2380,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2380,by decide⟩ : ParentId)=
    [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2743,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2380,by decide⟩ : ProductId)=
    [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2743,by decide⟩] := rfl

private def boundary98 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary103 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private theorem target_payload_2741 : productPayload (⟨2741,by decide⟩ : ProductId)=
    (⟨2741,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2741 :
    parentHistory (⟨2741,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨98,by decide⟩ : BaseId) := rfl

private theorem target_observation_2741 :
    finalObservation (⟨2741,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_2741 boundary_98

private theorem transition_2741 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2742 : productPayload (⟨2742,by decide⟩ : ProductId)=
    (⟨2742,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2742 :
    parentHistory (⟨2742,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨100,by decide⟩ : BaseId) := rfl

private theorem target_observation_2742 :
    finalObservation (⟨2742,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_2742 boundary_100

private theorem transition_2742 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2743 : productPayload (⟨2743,by decide⟩ : ProductId)=
    (⟨2743,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2743 :
    parentHistory (⟨2743,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨103,by decide⟩ : BaseId) := rfl

private theorem target_observation_2743 :
    finalObservation (⟨2743,by decide⟩ : ParentId)=boundaryObservation boundary103 :=
  final_observation_of_lookups _ _ _ target_last_2743 boundary_103

private theorem transition_2743 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2380 : RawRowAt 2380 := by
  change RawRowCertificate (⟨2380,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2380,by decide⟩ : ProductId) (⟨2380,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2743,by decide⟩] [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2743,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2741,by decide⟩ : ProductId) (⟨2741,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_2741
      target_observation_2741 transition_2741)
    (LocalRows.cons (pair_of_lookups (⟨2742,by decide⟩ : ProductId) (⟨2742,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_2742
      target_observation_2742 transition_2742)
    (LocalRows.cons (pair_of_lookups (⟨2743,by decide⟩ : ProductId) (⟨2743,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary103) target_payload_2743
      target_observation_2743 transition_2743)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2380.row_at_2380

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2380

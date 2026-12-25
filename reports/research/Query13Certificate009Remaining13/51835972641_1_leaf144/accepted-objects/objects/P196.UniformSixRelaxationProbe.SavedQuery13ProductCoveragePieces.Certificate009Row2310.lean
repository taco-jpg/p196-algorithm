import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2310. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2310

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2310,by decide⟩ : ProductId)=
    (⟨2310,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2310,by decide⟩ : ParentId)=
    [⟨2687,by decide⟩,⟨2688,by decide⟩,⟨2689,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2310,by decide⟩ : ProductId)=
    [⟨2687,by decide⟩,⟨2688,by decide⟩,⟨2689,by decide⟩] := rfl

private def boundary96 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary98 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private theorem target_payload_2687 : productPayload (⟨2687,by decide⟩ : ProductId)=
    (⟨2687,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2687 :
    parentHistory (⟨2687,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨96,by decide⟩ : BaseId) := rfl

private theorem target_observation_2687 :
    finalObservation (⟨2687,by decide⟩ : ParentId)=boundaryObservation boundary96 :=
  final_observation_of_lookups _ _ _ target_last_2687 boundary_96

private theorem transition_2687 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary96) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary96)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2688 : productPayload (⟨2688,by decide⟩ : ProductId)=
    (⟨2688,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2688 :
    parentHistory (⟨2688,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨98,by decide⟩ : BaseId) := rfl

private theorem target_observation_2688 :
    finalObservation (⟨2688,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_2688 boundary_98

private theorem transition_2688 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary98)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2689 : productPayload (⟨2689,by decide⟩ : ProductId)=
    (⟨2689,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2689 :
    parentHistory (⟨2689,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨100,by decide⟩ : BaseId) := rfl

private theorem target_observation_2689 :
    finalObservation (⟨2689,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_2689 boundary_100

private theorem transition_2689 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary100)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2310 : RawRowAt 2310 := by
  change RawRowCertificate (⟨2310,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2310,by decide⟩ : ProductId) (⟨2310,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2687,by decide⟩,⟨2688,by decide⟩,⟨2689,by decide⟩] [⟨2687,by decide⟩,⟨2688,by decide⟩,⟨2689,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2687,by decide⟩ : ProductId) (⟨2687,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary96) target_payload_2687
      target_observation_2687 transition_2687)
    (LocalRows.cons (pair_of_lookups (⟨2688,by decide⟩ : ProductId) (⟨2688,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_2688
      target_observation_2688 transition_2688)
    (LocalRows.cons (pair_of_lookups (⟨2689,by decide⟩ : ProductId) (⟨2689,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_2689
      target_observation_2689 transition_2689)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2310.row_at_2310

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2310

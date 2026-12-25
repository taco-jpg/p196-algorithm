import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2261. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2261

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2261,by decide⟩ : ProductId)=
    (⟨2261,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2261,by decide⟩ : ParentId)=
    [⟨2872,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2261,by decide⟩ : ProductId)=
    [⟨2872,by decide⟩] := rfl

private def boundary93 : Boundary := ⟨⟨3,by decide⟩,⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_93 : row (⟨93,by decide⟩ : BaseId)=boundary93 := rfl

private theorem target_payload_2872 : productPayload (⟨2872,by decide⟩ : ProductId)=
    (⟨2872,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2872 :
    parentHistory (⟨2872,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨93,by decide⟩ : BaseId) := rfl

private theorem target_observation_2872 :
    finalObservation (⟨2872,by decide⟩ : ParentId)=boundaryObservation boundary93 :=
  final_observation_of_lookups _ _ _ target_last_2872 boundary_93

private theorem transition_2872 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary93) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary93)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2261 : RawRowAt 2261 := by
  change RawRowCertificate (⟨2261,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2261,by decide⟩ : ProductId) (⟨2261,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2872,by decide⟩] [⟨2872,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2872,by decide⟩ : ProductId) (⟨2872,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary93) target_payload_2872
      target_observation_2872 transition_2872)
    (LocalRows.nil)

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2261.row_at_2261

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2261

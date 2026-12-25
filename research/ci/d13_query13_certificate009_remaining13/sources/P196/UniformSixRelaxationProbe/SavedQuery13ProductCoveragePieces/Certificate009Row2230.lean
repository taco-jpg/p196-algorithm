import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2230. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2230

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2230,by decide⟩ : ProductId)=
    (⟨2230,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2230,by decide⟩ : ParentId)=
    [⟨2837,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2230,by decide⟩ : ProductId)=
    [⟨2837,by decide⟩] := rfl

private def boundary105 : Boundary := ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private theorem target_payload_2837 : productPayload (⟨2837,by decide⟩ : ProductId)=
    (⟨2837,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2837 :
    parentHistory (⟨2837,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨105,by decide⟩ : BaseId) := rfl

private theorem target_observation_2837 :
    finalObservation (⟨2837,by decide⟩ : ParentId)=boundaryObservation boundary105 :=
  final_observation_of_lookups _ _ _ target_last_2837 boundary_105

private theorem transition_2837 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2230 : RawRowAt 2230 := by
  change RawRowCertificate (⟨2230,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2230,by decide⟩ : ProductId) (⟨2230,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2837,by decide⟩] [⟨2837,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2837,by decide⟩ : ProductId) (⟨2837,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105) target_payload_2837
      target_observation_2837 transition_2837)
    (LocalRows.nil)

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2230.row_at_2230

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2230

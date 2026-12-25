import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2219. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2219

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2219,by decide⟩ : ProductId)=
    (⟨2219,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2219,by decide⟩ : ParentId)=
    [⟨2799,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2219,by decide⟩ : ProductId)=
    [⟨2799,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private theorem target_payload_2799 : productPayload (⟨2799,by decide⟩ : ProductId)=
    (⟨2799,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2799 :
    parentHistory (⟨2799,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2799 :
    finalObservation (⟨2799,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2799 boundary_107

private theorem transition_2799 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2219 : RawRowAt 2219 := by
  change RawRowCertificate (⟨2219,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2219,by decide⟩ : ProductId) (⟨2219,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2799,by decide⟩] [⟨2799,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2799,by decide⟩ : ProductId) (⟨2799,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2799
      target_observation_2799 transition_2799)
    (LocalRows.nil)

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2219.row_at_2219

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2219

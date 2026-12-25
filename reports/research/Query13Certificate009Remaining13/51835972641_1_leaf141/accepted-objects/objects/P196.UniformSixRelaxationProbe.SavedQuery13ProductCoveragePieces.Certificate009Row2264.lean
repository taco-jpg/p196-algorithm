import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2264. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2264

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2264,by decide⟩ : ProductId)=
    (⟨2264,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2264,by decide⟩ : ParentId)=
    [⟨2881,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2264,by decide⟩ : ProductId)=
    [⟨2881,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private theorem target_payload_2881 : productPayload (⟨2881,by decide⟩ : ProductId)=
    (⟨2881,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2881 :
    parentHistory (⟨2881,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2881 :
    finalObservation (⟨2881,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2881 boundary_107

private theorem transition_2881 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2264 : RawRowAt 2264 := by
  change RawRowCertificate (⟨2264,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2264,by decide⟩ : ProductId) (⟨2264,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2881,by decide⟩] [⟨2881,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2881,by decide⟩ : ProductId) (⟨2881,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2881
      target_observation_2881 transition_2881)
    (LocalRows.nil)

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2264.row_at_2264

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2264

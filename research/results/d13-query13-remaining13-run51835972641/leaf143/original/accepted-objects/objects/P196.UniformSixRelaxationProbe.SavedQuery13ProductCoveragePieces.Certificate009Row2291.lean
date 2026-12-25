import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2291. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2291

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2291,by decide⟩ : ProductId)=
    (⟨2291,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2291,by decide⟩ : ParentId)=
    [⟨2909,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2291,by decide⟩ : ProductId)=
    [⟨2909,by decide⟩] := rfl

private def boundary94 : Boundary := ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_94 : row (⟨94,by decide⟩ : BaseId)=boundary94 := rfl

private theorem target_payload_2909 : productPayload (⟨2909,by decide⟩ : ProductId)=
    (⟨2909,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2909 :
    parentHistory (⟨2909,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨94,by decide⟩ : BaseId) := rfl

private theorem target_observation_2909 :
    finalObservation (⟨2909,by decide⟩ : ParentId)=boundaryObservation boundary94 :=
  final_observation_of_lookups _ _ _ target_last_2909 boundary_94

private theorem transition_2909 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary94) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary94)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2291 : RawRowAt 2291 := by
  change RawRowCertificate (⟨2291,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2291,by decide⟩ : ProductId) (⟨2291,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2909,by decide⟩] [⟨2909,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2909,by decide⟩ : ProductId) (⟨2909,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary94) target_payload_2909
      target_observation_2909 transition_2909)
    (LocalRows.nil)

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2291.row_at_2291

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2291

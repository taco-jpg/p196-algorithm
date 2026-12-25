import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2311. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2311

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2311,by decide⟩ : ProductId)=
    (⟨2311,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2311,by decide⟩ : ParentId)=
    [⟨2691,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2311,by decide⟩ : ProductId)=
    [⟨2691,by decide⟩] := rfl

private def boundary106 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_106 : row (⟨106,by decide⟩ : BaseId)=boundary106 := rfl

private theorem target_payload_2691 : productPayload (⟨2691,by decide⟩ : ProductId)=
    (⟨2691,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2691 :
    parentHistory (⟨2691,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨106,by decide⟩ : BaseId) := rfl

private theorem target_observation_2691 :
    finalObservation (⟨2691,by decide⟩ : ParentId)=boundaryObservation boundary106 :=
  final_observation_of_lookups _ _ _ target_last_2691 boundary_106

private theorem transition_2691 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary106) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary106)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2311 : RawRowAt 2311 := by
  change RawRowCertificate (⟨2311,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2311,by decide⟩ : ProductId) (⟨2311,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2691,by decide⟩] [⟨2691,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2691,by decide⟩ : ProductId) (⟨2691,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary106) target_payload_2691
      target_observation_2691 transition_2691)
    (LocalRows.nil)

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2311.row_at_2311

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2311

import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2320. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2320

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2320,by decide⟩ : ProductId)=
    (⟨2320,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2320,by decide⟩ : ParentId)=
    [⟨2761,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2320,by decide⟩ : ProductId)=
    [⟨2761,by decide⟩] := rfl

private def boundary106 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_106 : row (⟨106,by decide⟩ : BaseId)=boundary106 := rfl

private theorem target_payload_2761 : productPayload (⟨2761,by decide⟩ : ProductId)=
    (⟨2761,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2761 :
    parentHistory (⟨2761,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨106,by decide⟩ : BaseId) := rfl

private theorem target_observation_2761 :
    finalObservation (⟨2761,by decide⟩ : ParentId)=boundaryObservation boundary106 :=
  final_observation_of_lookups _ _ _ target_last_2761 boundary_106

private theorem transition_2761 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary106) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary106)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2320 : RawRowAt 2320 := by
  change RawRowCertificate (⟨2320,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2320,by decide⟩ : ProductId) (⟨2320,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2761,by decide⟩] [⟨2761,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2761,by decide⟩ : ProductId) (⟨2761,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary106) target_payload_2761
      target_observation_2761 transition_2761)
    (LocalRows.nil)

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2320.row_at_2320

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2320

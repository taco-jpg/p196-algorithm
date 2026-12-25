import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2202. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2202

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2202,by decide⟩ : ProductId)=
    (⟨2202,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2202,by decide⟩ : ParentId)=
    [⟨2902,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2202,by decide⟩ : ProductId)=
    [⟨2902,by decide⟩] := rfl

private def boundary95 : Boundary := ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private theorem target_payload_2902 : productPayload (⟨2902,by decide⟩ : ProductId)=
    (⟨2902,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2902 :
    parentHistory (⟨2902,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨95,by decide⟩ : BaseId) := rfl

private theorem target_observation_2902 :
    finalObservation (⟨2902,by decide⟩ : ParentId)=boundaryObservation boundary95 :=
  final_observation_of_lookups _ _ _ target_last_2902 boundary_95

private theorem transition_2902 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary95) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary95)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2202 : RawRowAt 2202 := by
  change RawRowCertificate (⟨2202,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2202,by decide⟩ : ProductId) (⟨2202,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2902,by decide⟩] [⟨2902,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2902,by decide⟩ : ProductId) (⟨2902,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary95) target_payload_2902
      target_observation_2902 transition_2902)
    (LocalRows.nil)

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2202.row_at_2202

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2202

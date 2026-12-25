import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2163. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2163

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2163,by decide⟩ : ProductId)=
    (⟨2163,by decide⟩,⟨1,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2163,by decide⟩ : ParentId)=
    [⟨2838,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2163,by decide⟩ : ProductId)=
    [⟨2838,by decide⟩] := rfl

private def boundary110 : Boundary := ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private theorem target_payload_2838 : productPayload (⟨2838,by decide⟩ : ProductId)=
    (⟨2838,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2838 :
    parentHistory (⟨2838,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨110,by decide⟩ : BaseId) := rfl

private theorem target_observation_2838 :
    finalObservation (⟨2838,by decide⟩ : ParentId)=boundaryObservation boundary110 :=
  final_observation_of_lookups _ _ _ target_last_2838 boundary_110

private theorem transition_2838 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨1,by decide⟩ : PackedState)
      (boundaryObservation boundary110) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨1,by decide⟩ : PackedState)
      (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2163 : RawRowAt 2163 := by
  change RawRowCertificate (⟨2163,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2163,by decide⟩ : ProductId) (⟨2163,by decide⟩ : ParentId)
    (⟨1,by decide⟩ : PackedState) [⟨2838,by decide⟩] [⟨2838,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2838,by decide⟩ : ProductId) (⟨2838,by decide⟩ : ParentId)
      (⟨1,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110) target_payload_2838
      target_observation_2838 transition_2838)
    (LocalRows.nil)

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2163.row_at_2163

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2163

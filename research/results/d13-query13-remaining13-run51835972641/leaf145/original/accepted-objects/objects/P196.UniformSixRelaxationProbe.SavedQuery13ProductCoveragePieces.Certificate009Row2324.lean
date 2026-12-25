import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2324. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2324

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2324,by decide⟩ : ProductId)=
    (⟨2324,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2324,by decide⟩ : ParentId)=
    [⟨2765,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2324,by decide⟩ : ProductId)=
    [⟨2765,by decide⟩] := rfl

private def boundary104 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private theorem target_payload_2765 : productPayload (⟨2765,by decide⟩ : ProductId)=
    (⟨2765,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2765 :
    parentHistory (⟨2765,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨104,by decide⟩ : BaseId) := rfl

private theorem target_observation_2765 :
    finalObservation (⟨2765,by decide⟩ : ParentId)=boundaryObservation boundary104 :=
  final_observation_of_lookups _ _ _ target_last_2765 boundary_104

private theorem transition_2765 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary104) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary104)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2324 : RawRowAt 2324 := by
  change RawRowCertificate (⟨2324,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2324,by decide⟩ : ProductId) (⟨2324,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2765,by decide⟩] [⟨2765,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2765,by decide⟩ : ProductId) (⟨2765,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary104) target_payload_2765
      target_observation_2765 transition_2765)
    (LocalRows.nil)

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2324.row_at_2324

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2324

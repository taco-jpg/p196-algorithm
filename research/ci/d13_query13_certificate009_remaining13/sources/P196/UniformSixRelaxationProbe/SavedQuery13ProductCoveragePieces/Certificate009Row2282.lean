import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2282. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2282

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2282,by decide⟩ : ProductId)=
    (⟨2282,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2282,by decide⟩ : ParentId)=
    [⟨2910,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2282,by decide⟩ : ProductId)=
    [⟨2910,by decide⟩] := rfl

private def boundary97 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_97 : row (⟨97,by decide⟩ : BaseId)=boundary97 := rfl

private theorem target_payload_2910 : productPayload (⟨2910,by decide⟩ : ProductId)=
    (⟨2910,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2910 :
    parentHistory (⟨2910,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨97,by decide⟩ : BaseId) := rfl

private theorem target_observation_2910 :
    finalObservation (⟨2910,by decide⟩ : ParentId)=boundaryObservation boundary97 :=
  final_observation_of_lookups _ _ _ target_last_2910 boundary_97

private theorem transition_2910 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2282 : RawRowAt 2282 := by
  change RawRowCertificate (⟨2282,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2282,by decide⟩ : ProductId) (⟨2282,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2910,by decide⟩] [⟨2910,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2910,by decide⟩ : ProductId) (⟨2910,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97) target_payload_2910
      target_observation_2910 transition_2910)
    (LocalRows.nil)

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2282.row_at_2282

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2282

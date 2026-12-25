import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2378. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2378

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2378,by decide⟩ : ProductId)=
    (⟨2378,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2378,by decide⟩ : ParentId)=
    [⟨2839,by decide⟩,⟨2840,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2378,by decide⟩ : ProductId)=
    [⟨2839,by decide⟩,⟨2840,by decide⟩] := rfl

private def boundary109 : Boundary := ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private def boundary110 : Boundary := ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private theorem target_payload_2839 : productPayload (⟨2839,by decide⟩ : ProductId)=
    (⟨2839,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2839 :
    parentHistory (⟨2839,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨109,by decide⟩ : BaseId) := rfl

private theorem target_observation_2839 :
    finalObservation (⟨2839,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2839 boundary_109

private theorem transition_2839 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2840 : productPayload (⟨2840,by decide⟩ : ProductId)=
    (⟨2840,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2840 :
    parentHistory (⟨2840,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨110,by decide⟩ : BaseId) := rfl

private theorem target_observation_2840 :
    finalObservation (⟨2840,by decide⟩ : ParentId)=boundaryObservation boundary110 :=
  final_observation_of_lookups _ _ _ target_last_2840 boundary_110

private theorem transition_2840 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2378 : RawRowAt 2378 := by
  change RawRowCertificate (⟨2378,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2378,by decide⟩ : ProductId) (⟨2378,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2839,by decide⟩,⟨2840,by decide⟩] [⟨2839,by decide⟩,⟨2840,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2839,by decide⟩ : ProductId) (⟨2839,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2839
      target_observation_2839 transition_2839)
    (LocalRows.cons (pair_of_lookups (⟨2840,by decide⟩ : ProductId) (⟨2840,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110) target_payload_2840
      target_observation_2840 transition_2840)
    (LocalRows.nil))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2378.row_at_2378

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2378

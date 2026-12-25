import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2199. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2199

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2199,by decide⟩ : ProductId)=
    (⟨2199,by decide⟩,⟨211,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2199,by decide⟩ : ParentId)=
    [⟨2891,by decide⟩,⟨2892,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2199,by decide⟩ : ProductId)=
    [⟨2891,by decide⟩,⟨2892,by decide⟩] := rfl

private def boundary109 : Boundary := ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private def boundary110 : Boundary := ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private theorem target_payload_2891 : productPayload (⟨2891,by decide⟩ : ProductId)=
    (⟨2891,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2891 :
    parentHistory (⟨2891,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨109,by decide⟩ : BaseId) := rfl

private theorem target_observation_2891 :
    finalObservation (⟨2891,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2891 boundary_109

private theorem transition_2891 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2892 : productPayload (⟨2892,by decide⟩ : ProductId)=
    (⟨2892,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2892 :
    parentHistory (⟨2892,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨110,by decide⟩ : BaseId) := rfl

private theorem target_observation_2892 :
    finalObservation (⟨2892,by decide⟩ : ParentId)=boundaryObservation boundary110 :=
  final_observation_of_lookups _ _ _ target_last_2892 boundary_110

private theorem transition_2892 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary110) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨211,by decide⟩ : PackedState)
      (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2199 : RawRowAt 2199 := by
  change RawRowCertificate (⟨2199,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2199,by decide⟩ : ProductId) (⟨2199,by decide⟩ : ParentId)
    (⟨211,by decide⟩ : PackedState) [⟨2891,by decide⟩,⟨2892,by decide⟩] [⟨2891,by decide⟩,⟨2892,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2891,by decide⟩ : ProductId) (⟨2891,by decide⟩ : ParentId)
      (⟨211,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2891
      target_observation_2891 transition_2891)
    (LocalRows.cons (pair_of_lookups (⟨2892,by decide⟩ : ProductId) (⟨2892,by decide⟩ : ParentId)
      (⟨211,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110) target_payload_2892
      target_observation_2892 transition_2892)
    (LocalRows.nil))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2199.row_at_2199

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2199

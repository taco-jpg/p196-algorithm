import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2277. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2277

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2277,by decide⟩ : ProductId)=
    (⟨2277,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2277,by decide⟩ : ParentId)=
    [⟨2847,by decide⟩,⟨2848,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2277,by decide⟩ : ProductId)=
    [⟨2847,by decide⟩,⟨2848,by decide⟩] := rfl

private def boundary94 : Boundary := ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_94 : row (⟨94,by decide⟩ : BaseId)=boundary94 := rfl

private def boundary97 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_97 : row (⟨97,by decide⟩ : BaseId)=boundary97 := rfl

private theorem target_payload_2847 : productPayload (⟨2847,by decide⟩ : ProductId)=
    (⟨2847,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2847 :
    parentHistory (⟨2847,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨94,by decide⟩ : BaseId) := rfl

private theorem target_observation_2847 :
    finalObservation (⟨2847,by decide⟩ : ParentId)=boundaryObservation boundary94 :=
  final_observation_of_lookups _ _ _ target_last_2847 boundary_94

private theorem transition_2847 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary94) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary94)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2848 : productPayload (⟨2848,by decide⟩ : ProductId)=
    (⟨2848,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2848 :
    parentHistory (⟨2848,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨97,by decide⟩ : BaseId) := rfl

private theorem target_observation_2848 :
    finalObservation (⟨2848,by decide⟩ : ParentId)=boundaryObservation boundary97 :=
  final_observation_of_lookups _ _ _ target_last_2848 boundary_97

private theorem transition_2848 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2277 : RawRowAt 2277 := by
  change RawRowCertificate (⟨2277,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2277,by decide⟩ : ProductId) (⟨2277,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2847,by decide⟩,⟨2848,by decide⟩] [⟨2847,by decide⟩,⟨2848,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2847,by decide⟩ : ProductId) (⟨2847,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary94) target_payload_2847
      target_observation_2847 transition_2847)
    (LocalRows.cons (pair_of_lookups (⟨2848,by decide⟩ : ProductId) (⟨2848,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97) target_payload_2848
      target_observation_2848 transition_2848)
    (LocalRows.nil))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2277.row_at_2277

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2277

import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2253. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2253

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2253,by decide⟩ : ProductId)=
    (⟨2253,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2253,by decide⟩ : ParentId)=
    [⟨2822,by decide⟩,⟨2823,by decide⟩,⟨2824,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2253,by decide⟩ : ProductId)=
    [⟨2822,by decide⟩,⟨2823,by decide⟩,⟨2824,by decide⟩] := rfl

private def boundary97 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_97 : row (⟨97,by decide⟩ : BaseId)=boundary97 := rfl

private def boundary101 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary104 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private theorem target_payload_2822 : productPayload (⟨2822,by decide⟩ : ProductId)=
    (⟨2822,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2822 :
    parentHistory (⟨2822,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨97,by decide⟩ : BaseId) := rfl

private theorem target_observation_2822 :
    finalObservation (⟨2822,by decide⟩ : ParentId)=boundaryObservation boundary97 :=
  final_observation_of_lookups _ _ _ target_last_2822 boundary_97

private theorem transition_2822 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2823 : productPayload (⟨2823,by decide⟩ : ProductId)=
    (⟨2823,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2823 :
    parentHistory (⟨2823,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨101,by decide⟩ : BaseId) := rfl

private theorem target_observation_2823 :
    finalObservation (⟨2823,by decide⟩ : ParentId)=boundaryObservation boundary101 :=
  final_observation_of_lookups _ _ _ target_last_2823 boundary_101

private theorem transition_2823 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary101) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary101)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2824 : productPayload (⟨2824,by decide⟩ : ProductId)=
    (⟨2824,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2824 :
    parentHistory (⟨2824,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨104,by decide⟩ : BaseId) := rfl

private theorem target_observation_2824 :
    finalObservation (⟨2824,by decide⟩ : ParentId)=boundaryObservation boundary104 :=
  final_observation_of_lookups _ _ _ target_last_2824 boundary_104

private theorem transition_2824 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary104) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary104)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2253 : RawRowAt 2253 := by
  change RawRowCertificate (⟨2253,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2253,by decide⟩ : ProductId) (⟨2253,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2822,by decide⟩,⟨2823,by decide⟩,⟨2824,by decide⟩] [⟨2822,by decide⟩,⟨2823,by decide⟩,⟨2824,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2822,by decide⟩ : ProductId) (⟨2822,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97) target_payload_2822
      target_observation_2822 transition_2822)
    (LocalRows.cons (pair_of_lookups (⟨2823,by decide⟩ : ProductId) (⟨2823,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary101) target_payload_2823
      target_observation_2823 transition_2823)
    (LocalRows.cons (pair_of_lookups (⟨2824,by decide⟩ : ProductId) (⟨2824,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary104) target_payload_2824
      target_observation_2824 transition_2824)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2253.row_at_2253

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2253

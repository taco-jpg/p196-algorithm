import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2266. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2266

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2266,by decide⟩ : ProductId)=
    (⟨2266,by decide⟩,⟨210,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2266,by decide⟩ : ParentId)=
    [⟨2886,by decide⟩,⟨2887,by decide⟩,⟨2888,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2266,by decide⟩ : ProductId)=
    [⟨2886,by decide⟩,⟨2887,by decide⟩,⟨2888,by decide⟩] := rfl

private def boundary99 : Boundary := ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary102 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary105 : Boundary := ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private theorem target_payload_2886 : productPayload (⟨2886,by decide⟩ : ProductId)=
    (⟨2886,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2886 :
    parentHistory (⟨2886,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨99,by decide⟩ : BaseId) := rfl

private theorem target_observation_2886 :
    finalObservation (⟨2886,by decide⟩ : ParentId)=boundaryObservation boundary99 :=
  final_observation_of_lookups _ _ _ target_last_2886 boundary_99

private theorem transition_2886 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary99) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary99)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2887 : productPayload (⟨2887,by decide⟩ : ProductId)=
    (⟨2887,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2887 :
    parentHistory (⟨2887,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨102,by decide⟩ : BaseId) := rfl

private theorem target_observation_2887 :
    finalObservation (⟨2887,by decide⟩ : ParentId)=boundaryObservation boundary102 :=
  final_observation_of_lookups _ _ _ target_last_2887 boundary_102

private theorem transition_2887 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary102) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary102)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2888 : productPayload (⟨2888,by decide⟩ : ProductId)=
    (⟨2888,by decide⟩,⟨28,by decide⟩) := rfl

private theorem target_last_2888 :
    parentHistory (⟨2888,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨105,by decide⟩ : BaseId) := rfl

private theorem target_observation_2888 :
    finalObservation (⟨2888,by decide⟩ : ParentId)=boundaryObservation boundary105 :=
  final_observation_of_lookups _ _ _ target_last_2888 boundary_105

private theorem transition_2888 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary105) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary105)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2266 : RawRowAt 2266 := by
  change RawRowCertificate (⟨2266,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2266,by decide⟩ : ProductId) (⟨2266,by decide⟩ : ParentId)
    (⟨210,by decide⟩ : PackedState) [⟨2886,by decide⟩,⟨2887,by decide⟩,⟨2888,by decide⟩] [⟨2886,by decide⟩,⟨2887,by decide⟩,⟨2888,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2886,by decide⟩ : ProductId) (⟨2886,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary99) target_payload_2886
      target_observation_2886 transition_2886)
    (LocalRows.cons (pair_of_lookups (⟨2887,by decide⟩ : ProductId) (⟨2887,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary102) target_payload_2887
      target_observation_2887 transition_2887)
    (LocalRows.cons (pair_of_lookups (⟨2888,by decide⟩ : ProductId) (⟨2888,by decide⟩ : ParentId)
      (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary105) target_payload_2888
      target_observation_2888 transition_2888)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2266.row_at_2266

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2266

import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2276. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2276

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2276,by decide⟩ : ProductId)=
    (⟨2276,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2276,by decide⟩ : ParentId)=
    [⟨2853,by decide⟩,⟨2854,by decide⟩,⟨2855,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2276,by decide⟩ : ProductId)=
    [⟨2853,by decide⟩,⟨2854,by decide⟩,⟨2855,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary := ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary := ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private theorem target_payload_2853 : productPayload (⟨2853,by decide⟩ : ProductId)=
    (⟨2853,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2853 :
    parentHistory (⟨2853,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2853 :
    finalObservation (⟨2853,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2853 boundary_107

private theorem transition_2853 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2854 : productPayload (⟨2854,by decide⟩ : ProductId)=
    (⟨2854,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2854 :
    parentHistory (⟨2854,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨108,by decide⟩ : BaseId) := rfl

private theorem target_observation_2854 :
    finalObservation (⟨2854,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_2854 boundary_108

private theorem transition_2854 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2855 : productPayload (⟨2855,by decide⟩ : ProductId)=
    (⟨2855,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2855 :
    parentHistory (⟨2855,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨109,by decide⟩ : BaseId) := rfl

private theorem target_observation_2855 :
    finalObservation (⟨2855,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2855 boundary_109

private theorem transition_2855 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2276 : RawRowAt 2276 := by
  change RawRowCertificate (⟨2276,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2276,by decide⟩ : ProductId) (⟨2276,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2853,by decide⟩,⟨2854,by decide⟩,⟨2855,by decide⟩] [⟨2853,by decide⟩,⟨2854,by decide⟩,⟨2855,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2853,by decide⟩ : ProductId) (⟨2853,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2853
      target_observation_2853 transition_2853)
    (LocalRows.cons (pair_of_lookups (⟨2854,by decide⟩ : ProductId) (⟨2854,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_2854
      target_observation_2854 transition_2854)
    (LocalRows.cons (pair_of_lookups (⟨2855,by decide⟩ : ProductId) (⟨2855,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2855
      target_observation_2855 transition_2855)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2276.row_at_2276

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2276

import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2247. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2247

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2247,by decide⟩ : ProductId)=
    (⟨2247,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2247,by decide⟩ : ParentId)=
    [⟨2796,by decide⟩,⟨2797,by decide⟩,⟨2798,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2247,by decide⟩ : ProductId)=
    [⟨2796,by decide⟩,⟨2797,by decide⟩,⟨2798,by decide⟩] := rfl

private def boundary107 : Boundary := ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary := ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary := ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private theorem target_payload_2796 : productPayload (⟨2796,by decide⟩ : ProductId)=
    (⟨2796,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2796 :
    parentHistory (⟨2796,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨107,by decide⟩ : BaseId) := rfl

private theorem target_observation_2796 :
    finalObservation (⟨2796,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_2796 boundary_107

private theorem transition_2796 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2797 : productPayload (⟨2797,by decide⟩ : ProductId)=
    (⟨2797,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2797 :
    parentHistory (⟨2797,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨108,by decide⟩ : BaseId) := rfl

private theorem target_observation_2797 :
    finalObservation (⟨2797,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_2797 boundary_108

private theorem transition_2797 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2798 : productPayload (⟨2798,by decide⟩ : ProductId)=
    (⟨2798,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2798 :
    parentHistory (⟨2798,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨109,by decide⟩ : BaseId) := rfl

private theorem target_observation_2798 :
    finalObservation (⟨2798,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2798 boundary_109

private theorem transition_2798 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2247 : RawRowAt 2247 := by
  change RawRowCertificate (⟨2247,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2247,by decide⟩ : ProductId) (⟨2247,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2796,by decide⟩,⟨2797,by decide⟩,⟨2798,by decide⟩] [⟨2796,by decide⟩,⟨2797,by decide⟩,⟨2798,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2796,by decide⟩ : ProductId) (⟨2796,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_2796
      target_observation_2796 transition_2796)
    (LocalRows.cons (pair_of_lookups (⟨2797,by decide⟩ : ProductId) (⟨2797,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_2797
      target_observation_2797 transition_2797)
    (LocalRows.cons (pair_of_lookups (⟨2798,by decide⟩ : ProductId) (⟨2798,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2798
      target_observation_2798 transition_2798)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2247.row_at_2247

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2247

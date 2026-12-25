import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2312. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2312

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2312,by decide⟩ : ProductId)=
    (⟨2312,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2312,by decide⟩ : ParentId)=
    [⟨2692,by decide⟩,⟨2693,by decide⟩,⟨2694,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2312,by decide⟩ : ProductId)=
    [⟨2692,by decide⟩,⟨2693,by decide⟩,⟨2694,by decide⟩] := rfl

private def boundary97 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_97 : row (⟨97,by decide⟩ : BaseId)=boundary97 := rfl

private def boundary101 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary104 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private theorem target_payload_2692 : productPayload (⟨2692,by decide⟩ : ProductId)=
    (⟨2692,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2692 :
    parentHistory (⟨2692,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨97,by decide⟩ : BaseId) := rfl

private theorem target_observation_2692 :
    finalObservation (⟨2692,by decide⟩ : ParentId)=boundaryObservation boundary97 :=
  final_observation_of_lookups _ _ _ target_last_2692 boundary_97

private theorem transition_2692 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2693 : productPayload (⟨2693,by decide⟩ : ProductId)=
    (⟨2693,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2693 :
    parentHistory (⟨2693,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨101,by decide⟩ : BaseId) := rfl

private theorem target_observation_2693 :
    finalObservation (⟨2693,by decide⟩ : ParentId)=boundaryObservation boundary101 :=
  final_observation_of_lookups _ _ _ target_last_2693 boundary_101

private theorem transition_2693 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary101) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary101)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2694 : productPayload (⟨2694,by decide⟩ : ProductId)=
    (⟨2694,by decide⟩,⟨0,by decide⟩) := rfl

private theorem target_last_2694 :
    parentHistory (⟨2694,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨104,by decide⟩ : BaseId) := rfl

private theorem target_observation_2694 :
    finalObservation (⟨2694,by decide⟩ : ParentId)=boundaryObservation boundary104 :=
  final_observation_of_lookups _ _ _ target_last_2694 boundary_104

private theorem transition_2694 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary104) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary104)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2312 : RawRowAt 2312 := by
  change RawRowCertificate (⟨2312,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2312,by decide⟩ : ProductId) (⟨2312,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [⟨2692,by decide⟩,⟨2693,by decide⟩,⟨2694,by decide⟩] [⟨2692,by decide⟩,⟨2693,by decide⟩,⟨2694,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2692,by decide⟩ : ProductId) (⟨2692,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97) target_payload_2692
      target_observation_2692 transition_2692)
    (LocalRows.cons (pair_of_lookups (⟨2693,by decide⟩ : ProductId) (⟨2693,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary101) target_payload_2693
      target_observation_2693 transition_2693)
    (LocalRows.cons (pair_of_lookups (⟨2694,by decide⟩ : ProductId) (⟨2694,by decide⟩ : ParentId)
      (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary104) target_payload_2694
      target_observation_2694 transition_2694)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2312.row_at_2312

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2312

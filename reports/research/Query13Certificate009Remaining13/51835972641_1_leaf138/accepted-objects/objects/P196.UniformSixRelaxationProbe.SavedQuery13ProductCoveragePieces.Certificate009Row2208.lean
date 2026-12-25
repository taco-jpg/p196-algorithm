import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2208. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2208

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2208,by decide⟩ : ProductId)=
    (⟨2208,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2208,by decide⟩ : ParentId)=
    [⟨2745,by decide⟩,⟨2746,by decide⟩,⟨2747,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2208,by decide⟩ : ProductId)=
    [⟨2745,by decide⟩,⟨2746,by decide⟩,⟨2747,by decide⟩] := rfl

private def boundary97 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_97 : row (⟨97,by decide⟩ : BaseId)=boundary97 := rfl

private def boundary101 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary104 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private theorem target_payload_2745 : productPayload (⟨2745,by decide⟩ : ProductId)=
    (⟨2745,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2745 :
    parentHistory (⟨2745,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨97,by decide⟩ : BaseId) := rfl

private theorem target_observation_2745 :
    finalObservation (⟨2745,by decide⟩ : ParentId)=boundaryObservation boundary97 :=
  final_observation_of_lookups _ _ _ target_last_2745 boundary_97

private theorem transition_2745 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary97) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary97)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2746 : productPayload (⟨2746,by decide⟩ : ProductId)=
    (⟨2746,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2746 :
    parentHistory (⟨2746,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨101,by decide⟩ : BaseId) := rfl

private theorem target_observation_2746 :
    finalObservation (⟨2746,by decide⟩ : ParentId)=boundaryObservation boundary101 :=
  final_observation_of_lookups _ _ _ target_last_2746 boundary_101

private theorem transition_2746 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary101) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary101)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2747 : productPayload (⟨2747,by decide⟩ : ProductId)=
    (⟨2747,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2747 :
    parentHistory (⟨2747,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨104,by decide⟩ : BaseId) := rfl

private theorem target_observation_2747 :
    finalObservation (⟨2747,by decide⟩ : ParentId)=boundaryObservation boundary104 :=
  final_observation_of_lookups _ _ _ target_last_2747 boundary_104

private theorem transition_2747 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary104) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary104)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2208 : RawRowAt 2208 := by
  change RawRowCertificate (⟨2208,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2208,by decide⟩ : ProductId) (⟨2208,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2745,by decide⟩,⟨2746,by decide⟩,⟨2747,by decide⟩] [⟨2745,by decide⟩,⟨2746,by decide⟩,⟨2747,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2745,by decide⟩ : ProductId) (⟨2745,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary97) target_payload_2745
      target_observation_2745 transition_2745)
    (LocalRows.cons (pair_of_lookups (⟨2746,by decide⟩ : ProductId) (⟨2746,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary101) target_payload_2746
      target_observation_2746 transition_2746)
    (LocalRows.cons (pair_of_lookups (⟨2747,by decide⟩ : ProductId) (⟨2747,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary104) target_payload_2747
      target_observation_2747 transition_2747)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2208.row_at_2208

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2208

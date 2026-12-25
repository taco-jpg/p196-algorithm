import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Exact original row 2960. Its first parent arrow is rejected; its two remaining
arrows retain their exact original IDs, order and after-states. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Row2960

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2960,by decide⟩ : ProductId)=
    (⟨2,by decide⟩,⟨597,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2,by decide⟩ : ParentId)=
    [⟨2929,by decide⟩,⟨757,by decide⟩,⟨758,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2960,by decide⟩ : ProductId)=
    [⟨757,by decide⟩,⟨758,by decide⟩] := rfl

private def boundary139 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private def boundary141 : Boundary :=
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private def boundary143 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩

private theorem boundary_139 : row (⟨139,by decide⟩ : BaseId)=boundary139 := rfl
private theorem boundary_141 : row (⟨141,by decide⟩ : BaseId)=boundary141 := rfl
private theorem boundary_143 : row (⟨143,by decide⟩ : BaseId)=boundary143 := rfl

private theorem target_last_2929 :
    parentHistory (⟨2929,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨139,by decide⟩ : BaseId) := rfl
private theorem target_last_757 :
    parentHistory (⟨757,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨141,by decide⟩ : BaseId) := rfl
private theorem target_last_758 :
    parentHistory (⟨758,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨143,by decide⟩ : BaseId) := rfl

private theorem target_observation_2929 :
    finalObservation (⟨2929,by decide⟩ : ParentId)=boundaryObservation boundary139 :=
  final_observation_of_lookups _ _ _ target_last_2929 boundary_139
private theorem target_observation_757 :
    finalObservation (⟨757,by decide⟩ : ParentId)=boundaryObservation boundary141 :=
  final_observation_of_lookups _ _ _ target_last_757 boundary_141
private theorem target_observation_758 :
    finalObservation (⟨758,by decide⟩ : ParentId)=boundaryObservation boundary143 :=
  final_observation_of_lookups _ _ _ target_last_758 boundary_143

private theorem rejected_2929 :
    ¬ FiniteTenRowGapMonitor.packedMonitorOK (⟨597,by decide⟩ : PackedState)
      (finalObservation (⟨2929,by decide⟩ : ParentId)) := by
  rw [target_observation_2929]
  decide +kernel

private theorem target_payload_757 : productPayload (⟨757,by decide⟩ : ProductId)=
    (⟨757,by decide⟩,⟨0,by decide⟩) := rfl
private theorem target_payload_758 : productPayload (⟨758,by decide⟩ : ProductId)=
    (⟨758,by decide⟩,⟨0,by decide⟩) := rfl

private theorem transition_757 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨597,by decide⟩ : PackedState)
      (boundaryObservation boundary141) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨597,by decide⟩ : PackedState)
      (boundaryObservation boundary141)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem transition_758 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨597,by decide⟩ : PackedState)
      (boundaryObservation boundary143) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨597,by decide⟩ : PackedState)
      (boundaryObservation boundary143)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2960 : RawRowAt 2960 := by
  change RawRowCertificate (⟨2960,by decide⟩ : ProductId)
  apply raw_row_of_rejected_head
    (⟨2960,by decide⟩ : ProductId) (⟨2,by decide⟩ : ParentId)
    (⟨597,by decide⟩ : PackedState)
    [⟨757,by decide⟩,⟨758,by decide⟩] (⟨2929,by decide⟩ : ParentId)
    [⟨757,by decide⟩,⟨758,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing rejected_2929
  exact LocalRows.cons (pair_of_lookups
      (⟨757,by decide⟩ : ProductId) (⟨757,by decide⟩ : ParentId)
      (⟨597,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary141) target_payload_757
      target_observation_757 transition_757)
    (LocalRows.cons (pair_of_lookups
      (⟨758,by decide⟩ : ProductId) (⟨758,by decide⟩ : ParentId)
      (⟨597,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary143) target_payload_758
      target_observation_758 transition_758)
    LocalRows.nil)

#print axioms row_at_2960

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Row2960

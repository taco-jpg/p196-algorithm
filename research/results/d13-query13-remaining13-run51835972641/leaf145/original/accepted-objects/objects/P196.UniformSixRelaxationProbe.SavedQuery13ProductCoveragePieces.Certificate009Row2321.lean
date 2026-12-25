import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2321. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2321

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2321,by decide⟩ : ProductId)=
    (⟨2321,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2321,by decide⟩ : ParentId)=
    [⟨2762,by decide⟩,⟨2763,by decide⟩,⟨2764,by decide⟩] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2321,by decide⟩ : ProductId)=
    [⟨2762,by decide⟩,⟨2763,by decide⟩,⟨2764,by decide⟩] := rfl

private def boundary97 : Boundary := ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_97 : row (⟨97,by decide⟩ : BaseId)=boundary97 := rfl

private def boundary101 : Boundary := ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary104 : Boundary := ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private theorem target_payload_2762 : productPayload (⟨2762,by decide⟩ : ProductId)=
    (⟨2762,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2762 :
    parentHistory (⟨2762,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨97,by decide⟩ : BaseId) := rfl

private theorem target_observation_2762 :
    finalObservation (⟨2762,by decide⟩ : ParentId)=boundaryObservation boundary97 :=
  final_observation_of_lookups _ _ _ target_last_2762 boundary_97

private theorem transition_2762 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary97) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary97)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2763 : productPayload (⟨2763,by decide⟩ : ProductId)=
    (⟨2763,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2763 :
    parentHistory (⟨2763,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨101,by decide⟩ : BaseId) := rfl

private theorem target_observation_2763 :
    finalObservation (⟨2763,by decide⟩ : ParentId)=boundaryObservation boundary101 :=
  final_observation_of_lookups _ _ _ target_last_2763 boundary_101

private theorem transition_2763 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary101) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary101)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_payload_2764 : productPayload (⟨2764,by decide⟩ : ProductId)=
    (⟨2764,by decide⟩,⟨392,by decide⟩) := rfl

private theorem target_last_2764 :
    parentHistory (⟨2764,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
      (⟨104,by decide⟩ : BaseId) := rfl

private theorem target_observation_2764 :
    finalObservation (⟨2764,by decide⟩ : ParentId)=boundaryObservation boundary104 :=
  final_observation_of_lookups _ _ _ target_last_2764 boundary_104

private theorem transition_2764 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary104) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary104)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2321 : RawRowAt 2321 := by
  change RawRowCertificate (⟨2321,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2321,by decide⟩ : ProductId) (⟨2321,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [⟨2762,by decide⟩,⟨2763,by decide⟩,⟨2764,by decide⟩] [⟨2762,by decide⟩,⟨2763,by decide⟩,⟨2764,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups (⟨2762,by decide⟩ : ProductId) (⟨2762,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary97) target_payload_2762
      target_observation_2762 transition_2762)
    (LocalRows.cons (pair_of_lookups (⟨2763,by decide⟩ : ProductId) (⟨2763,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary101) target_payload_2763
      target_observation_2763 transition_2763)
    (LocalRows.cons (pair_of_lookups (⟨2764,by decide⟩ : ProductId) (⟨2764,by decide⟩ : ParentId)
      (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary104) target_payload_2764
      target_observation_2764 transition_2764)
    (LocalRows.nil)))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2321.row_at_2321

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2321

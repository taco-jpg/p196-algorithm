import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2944 through 2959. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block184

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2944

private theorem source_payload : productPayload (⟨2944,by decide⟩ : ProductId)=
    (⟨2944,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2944,by decide⟩ : ParentId)=
    [⟨2118,by decide⟩,⟨2119,by decide⟩,⟨2120,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2944,by decide⟩ : ProductId)=
    [⟨2118,by decide⟩,⟨2119,by decide⟩,⟨2120,by decide⟩] := rfl

private def boundary42 : Boundary :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_42 : row (⟨42,by decide⟩ : BaseId)=boundary42 := rfl

private def boundary43 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_43 : row (⟨43,by decide⟩ : BaseId)=boundary43 := rfl

private def boundary48 : Boundary :=
  ⟨⟨1,by decide⟩,⟨7,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_48 : row (⟨48,by decide⟩ : BaseId)=boundary48 := rfl

private theorem target_last_0 : parentHistory (⟨2118,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨42,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2118,by decide⟩ : ParentId)=boundaryObservation boundary42 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_42
private theorem target_payload_0 : productPayload (⟨2118,by decide⟩ : ProductId)=
    (⟨2118,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary42) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary42)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2119,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨43,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2119,by decide⟩ : ParentId)=boundaryObservation boundary43 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_43
private theorem target_payload_1 : productPayload (⟨2119,by decide⟩ : ProductId)=
    (⟨2119,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary43) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary43)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2120,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨48,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2120,by decide⟩ : ParentId)=boundaryObservation boundary48 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_48
private theorem target_payload_2 : productPayload (⟨2120,by decide⟩ : ProductId)=
    (⟨2120,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary48) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary48)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2944 : RawRowAt 2944 := by
  change RawRowCertificate (⟨2944,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2944,by decide⟩ : ProductId) (⟨2944,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2118,by decide⟩,⟨2119,by decide⟩,⟨2120,by decide⟩] [⟨2118,by decide⟩,⟨2119,by decide⟩,⟨2120,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2118,by decide⟩ : ProductId) (⟨2118,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary42) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2119,by decide⟩ : ProductId) (⟨2119,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary43) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2120,by decide⟩ : ProductId) (⟨2120,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary48) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2944

namespace Row2945

private theorem source_payload : productPayload (⟨2945,by decide⟩ : ProductId)=
    (⟨2945,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2945,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2945,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2945 : RawRowAt 2945 := by
  change RawRowCertificate (⟨2945,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2945,by decide⟩ : ProductId) (⟨2945,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2945

namespace Row2946

private theorem source_payload : productPayload (⟨2946,by decide⟩ : ProductId)=
    (⟨2946,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2946,by decide⟩ : ParentId)=
    [⟨2950,by decide⟩,⟨2951,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2946,by decide⟩ : ProductId)=
    [⟨2950,by decide⟩,⟨2951,by decide⟩] := rfl

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

private theorem target_last_0 : parentHistory (⟨2950,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨0,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2950,by decide⟩ : ParentId)=boundaryObservation boundary0 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_0
private theorem target_payload_0 : productPayload (⟨2950,by decide⟩ : ProductId)=
    (⟨2950,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary0) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2951,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨1,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2951,by decide⟩ : ParentId)=boundaryObservation boundary1 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_1
private theorem target_payload_1 : productPayload (⟨2951,by decide⟩ : ProductId)=
    (⟨2951,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary1) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2946 : RawRowAt 2946 := by
  change RawRowCertificate (⟨2946,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2946,by decide⟩ : ProductId) (⟨2946,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2950,by decide⟩,⟨2951,by decide⟩] [⟨2950,by decide⟩,⟨2951,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2950,by decide⟩ : ProductId) (⟨2950,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary0) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2951,by decide⟩ : ProductId) (⟨2951,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary1) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2946

namespace Row2947

private theorem source_payload : productPayload (⟨2947,by decide⟩ : ProductId)=
    (⟨2947,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2947,by decide⟩ : ParentId)=
    [⟨2952,by decide⟩,⟨2953,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2947,by decide⟩ : ProductId)=
    [⟨2952,by decide⟩,⟨2953,by decide⟩] := rfl

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

private theorem target_last_0 : parentHistory (⟨2952,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨0,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2952,by decide⟩ : ParentId)=boundaryObservation boundary0 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_0
private theorem target_payload_0 : productPayload (⟨2952,by decide⟩ : ProductId)=
    (⟨2952,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary0) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2953,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨1,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2953,by decide⟩ : ParentId)=boundaryObservation boundary1 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_1
private theorem target_payload_1 : productPayload (⟨2953,by decide⟩ : ProductId)=
    (⟨2953,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary1) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2947 : RawRowAt 2947 := by
  change RawRowCertificate (⟨2947,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2947,by decide⟩ : ProductId) (⟨2947,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2952,by decide⟩,⟨2953,by decide⟩] [⟨2952,by decide⟩,⟨2953,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2952,by decide⟩ : ProductId) (⟨2952,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary0) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2953,by decide⟩ : ProductId) (⟨2953,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary1) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2947

namespace Row2948

private theorem source_payload : productPayload (⟨2948,by decide⟩ : ProductId)=
    (⟨2948,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2948,by decide⟩ : ParentId)=
    [⟨2954,by decide⟩,⟨2951,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2948,by decide⟩ : ProductId)=
    [⟨2954,by decide⟩,⟨2951,by decide⟩] := rfl

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

private theorem target_last_0 : parentHistory (⟨2954,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨0,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2954,by decide⟩ : ParentId)=boundaryObservation boundary0 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_0
private theorem target_payload_0 : productPayload (⟨2954,by decide⟩ : ProductId)=
    (⟨2954,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary0) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2951,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨1,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2951,by decide⟩ : ParentId)=boundaryObservation boundary1 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_1
private theorem target_payload_1 : productPayload (⟨2951,by decide⟩ : ProductId)=
    (⟨2951,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary1) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2948 : RawRowAt 2948 := by
  change RawRowCertificate (⟨2948,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2948,by decide⟩ : ProductId) (⟨2948,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2954,by decide⟩,⟨2951,by decide⟩] [⟨2954,by decide⟩,⟨2951,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2954,by decide⟩ : ProductId) (⟨2954,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary0) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2951,by decide⟩ : ProductId) (⟨2951,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary1) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2948

namespace Row2949

private theorem source_payload : productPayload (⟨2949,by decide⟩ : ProductId)=
    (⟨2949,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2949,by decide⟩ : ParentId)=
    [⟨2955,by decide⟩,⟨2956,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2949,by decide⟩ : ProductId)=
    [⟨2955,by decide⟩,⟨2956,by decide⟩] := rfl

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

private theorem target_last_0 : parentHistory (⟨2955,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨0,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2955,by decide⟩ : ParentId)=boundaryObservation boundary0 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_0
private theorem target_payload_0 : productPayload (⟨2955,by decide⟩ : ProductId)=
    (⟨2955,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary0) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2956,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨1,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2956,by decide⟩ : ParentId)=boundaryObservation boundary1 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_1
private theorem target_payload_1 : productPayload (⟨2956,by decide⟩ : ProductId)=
    (⟨2956,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary1) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2949 : RawRowAt 2949 := by
  change RawRowCertificate (⟨2949,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2949,by decide⟩ : ProductId) (⟨2949,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2955,by decide⟩,⟨2956,by decide⟩] [⟨2955,by decide⟩,⟨2956,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2955,by decide⟩ : ProductId) (⟨2955,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary0) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2956,by decide⟩ : ProductId) (⟨2956,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary1) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2949

namespace Row2950

private theorem source_payload : productPayload (⟨2950,by decide⟩ : ProductId)=
    (⟨2950,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2950,by decide⟩ : ParentId)=
    [⟨1923,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2950,by decide⟩ : ProductId)=
    [⟨1923,by decide⟩] := rfl

private def boundary48 : Boundary :=
  ⟨⟨1,by decide⟩,⟨7,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_48 : row (⟨48,by decide⟩ : BaseId)=boundary48 := rfl

private theorem target_last_0 : parentHistory (⟨1923,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨48,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨1923,by decide⟩ : ParentId)=boundaryObservation boundary48 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_48
private theorem target_payload_0 : productPayload (⟨1923,by decide⟩ : ProductId)=
    (⟨1923,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary48) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary48)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2950 : RawRowAt 2950 := by
  change RawRowCertificate (⟨2950,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2950,by decide⟩ : ProductId) (⟨2950,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨1923,by decide⟩] [⟨1923,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨1923,by decide⟩ : ProductId) (⟨1923,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary48) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2950

namespace Row2951

private theorem source_payload : productPayload (⟨2951,by decide⟩ : ProductId)=
    (⟨2951,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2951,by decide⟩ : ParentId)=
    [⟨1924,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2951,by decide⟩ : ProductId)=
    [⟨1924,by decide⟩] := rfl

private def boundary42 : Boundary :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_42 : row (⟨42,by decide⟩ : BaseId)=boundary42 := rfl

private theorem target_last_0 : parentHistory (⟨1924,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨42,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨1924,by decide⟩ : ParentId)=boundaryObservation boundary42 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_42
private theorem target_payload_0 : productPayload (⟨1924,by decide⟩ : ProductId)=
    (⟨1924,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary42) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary42)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2951 : RawRowAt 2951 := by
  change RawRowCertificate (⟨2951,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2951,by decide⟩ : ProductId) (⟨2951,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨1924,by decide⟩] [⟨1924,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨1924,by decide⟩ : ProductId) (⟨1924,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary42) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2951

namespace Row2952

private theorem source_payload : productPayload (⟨2952,by decide⟩ : ProductId)=
    (⟨2952,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2952,by decide⟩ : ParentId)=
    [⟨2118,by decide⟩,⟨2119,by decide⟩,⟨2120,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2952,by decide⟩ : ProductId)=
    [⟨2118,by decide⟩,⟨2119,by decide⟩,⟨2120,by decide⟩] := rfl

private def boundary42 : Boundary :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_42 : row (⟨42,by decide⟩ : BaseId)=boundary42 := rfl

private def boundary43 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_43 : row (⟨43,by decide⟩ : BaseId)=boundary43 := rfl

private def boundary48 : Boundary :=
  ⟨⟨1,by decide⟩,⟨7,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_48 : row (⟨48,by decide⟩ : BaseId)=boundary48 := rfl

private theorem target_last_0 : parentHistory (⟨2118,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨42,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2118,by decide⟩ : ParentId)=boundaryObservation boundary42 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_42
private theorem target_payload_0 : productPayload (⟨2118,by decide⟩ : ProductId)=
    (⟨2118,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary42) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary42)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2119,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨43,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2119,by decide⟩ : ParentId)=boundaryObservation boundary43 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_43
private theorem target_payload_1 : productPayload (⟨2119,by decide⟩ : ProductId)=
    (⟨2119,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary43) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary43)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2120,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨48,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2120,by decide⟩ : ParentId)=boundaryObservation boundary48 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_48
private theorem target_payload_2 : productPayload (⟨2120,by decide⟩ : ProductId)=
    (⟨2120,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary48) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary48)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2952 : RawRowAt 2952 := by
  change RawRowCertificate (⟨2952,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2952,by decide⟩ : ProductId) (⟨2952,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2118,by decide⟩,⟨2119,by decide⟩,⟨2120,by decide⟩] [⟨2118,by decide⟩,⟨2119,by decide⟩,⟨2120,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2118,by decide⟩ : ProductId) (⟨2118,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary42) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2119,by decide⟩ : ProductId) (⟨2119,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary43) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2120,by decide⟩ : ProductId) (⟨2120,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary48) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2952

namespace Row2953

private theorem source_payload : productPayload (⟨2953,by decide⟩ : ProductId)=
    (⟨2953,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2953,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2953,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2953 : RawRowAt 2953 := by
  change RawRowCertificate (⟨2953,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2953,by decide⟩ : ProductId) (⟨2953,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2953

namespace Row2954

private theorem source_payload : productPayload (⟨2954,by decide⟩ : ProductId)=
    (⟨2954,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2954,by decide⟩ : ParentId)=
    [⟨1921,by decide⟩,⟨1922,by decide⟩,⟨1923,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2954,by decide⟩ : ProductId)=
    [⟨1921,by decide⟩,⟨1922,by decide⟩,⟨1923,by decide⟩] := rfl

private def boundary42 : Boundary :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_42 : row (⟨42,by decide⟩ : BaseId)=boundary42 := rfl

private def boundary43 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_43 : row (⟨43,by decide⟩ : BaseId)=boundary43 := rfl

private def boundary48 : Boundary :=
  ⟨⟨1,by decide⟩,⟨7,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_48 : row (⟨48,by decide⟩ : BaseId)=boundary48 := rfl

private theorem target_last_0 : parentHistory (⟨1921,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨42,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨1921,by decide⟩ : ParentId)=boundaryObservation boundary42 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_42
private theorem target_payload_0 : productPayload (⟨1921,by decide⟩ : ProductId)=
    (⟨1921,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary42) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary42)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨1922,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨43,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨1922,by decide⟩ : ParentId)=boundaryObservation boundary43 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_43
private theorem target_payload_1 : productPayload (⟨1922,by decide⟩ : ProductId)=
    (⟨1922,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary43) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary43)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨1923,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨48,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨1923,by decide⟩ : ParentId)=boundaryObservation boundary48 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_48
private theorem target_payload_2 : productPayload (⟨1923,by decide⟩ : ProductId)=
    (⟨1923,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary48) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary48)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2954 : RawRowAt 2954 := by
  change RawRowCertificate (⟨2954,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2954,by decide⟩ : ProductId) (⟨2954,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨1921,by decide⟩,⟨1922,by decide⟩,⟨1923,by decide⟩] [⟨1921,by decide⟩,⟨1922,by decide⟩,⟨1923,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨1921,by decide⟩ : ProductId) (⟨1921,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary42) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨1922,by decide⟩ : ProductId) (⟨1922,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary43) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨1923,by decide⟩ : ProductId) (⟨1923,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary48) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2954

namespace Row2955

private theorem source_payload : productPayload (⟨2955,by decide⟩ : ProductId)=
    (⟨2955,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2955,by decide⟩ : ParentId)=
    [⟨2118,by decide⟩,⟨2119,by decide⟩,⟨2120,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2955,by decide⟩ : ProductId)=
    [⟨2118,by decide⟩,⟨2119,by decide⟩,⟨2120,by decide⟩] := rfl

private def boundary42 : Boundary :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_42 : row (⟨42,by decide⟩ : BaseId)=boundary42 := rfl

private def boundary43 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_43 : row (⟨43,by decide⟩ : BaseId)=boundary43 := rfl

private def boundary48 : Boundary :=
  ⟨⟨1,by decide⟩,⟨7,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_48 : row (⟨48,by decide⟩ : BaseId)=boundary48 := rfl

private theorem target_last_0 : parentHistory (⟨2118,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨42,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2118,by decide⟩ : ParentId)=boundaryObservation boundary42 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_42
private theorem target_payload_0 : productPayload (⟨2118,by decide⟩ : ProductId)=
    (⟨2118,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary42) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary42)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2119,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨43,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2119,by decide⟩ : ParentId)=boundaryObservation boundary43 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_43
private theorem target_payload_1 : productPayload (⟨2119,by decide⟩ : ProductId)=
    (⟨2119,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary43) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary43)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2120,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨48,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2120,by decide⟩ : ParentId)=boundaryObservation boundary48 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_48
private theorem target_payload_2 : productPayload (⟨2120,by decide⟩ : ProductId)=
    (⟨2120,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary48) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary48)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2955 : RawRowAt 2955 := by
  change RawRowCertificate (⟨2955,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2955,by decide⟩ : ProductId) (⟨2955,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2118,by decide⟩,⟨2119,by decide⟩,⟨2120,by decide⟩] [⟨2118,by decide⟩,⟨2119,by decide⟩,⟨2120,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2118,by decide⟩ : ProductId) (⟨2118,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary42) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2119,by decide⟩ : ProductId) (⟨2119,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary43) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2120,by decide⟩ : ProductId) (⟨2120,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary48) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2955

namespace Row2956

private theorem source_payload : productPayload (⟨2956,by decide⟩ : ProductId)=
    (⟨2956,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2956,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2956,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2956 : RawRowAt 2956 := by
  change RawRowCertificate (⟨2956,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2956,by decide⟩ : ProductId) (⟨2956,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2956

namespace Row2957

private theorem source_payload : productPayload (⟨2957,by decide⟩ : ProductId)=
    (⟨2069,by decide⟩,⟨6,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2069,by decide⟩ : ParentId)=
    [⟨2235,by decide⟩,⟨2236,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2957,by decide⟩ : ProductId)=
    [⟨2958,by decide⟩,⟨2236,by decide⟩] := rfl

private def boundary60 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_60 : row (⟨60,by decide⟩ : BaseId)=boundary60 := rfl

private def boundary61 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_61 : row (⟨61,by decide⟩ : BaseId)=boundary61 := rfl

private theorem target_last_0 : parentHistory (⟨2235,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨60,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2235,by decide⟩ : ParentId)=boundaryObservation boundary60 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_60
private theorem target_payload_0 : productPayload (⟨2958,by decide⟩ : ProductId)=
    (⟨2235,by decide⟩,⟨203,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨6,by decide⟩ : PackedState) (boundaryObservation boundary60) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨6,by decide⟩ : PackedState) (boundaryObservation boundary60)=(⟨203,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2236,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨61,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2236,by decide⟩ : ParentId)=boundaryObservation boundary61 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_61
private theorem target_payload_1 : productPayload (⟨2236,by decide⟩ : ProductId)=
    (⟨2236,by decide⟩,⟨196,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨6,by decide⟩ : PackedState) (boundaryObservation boundary61) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨6,by decide⟩ : PackedState) (boundaryObservation boundary61)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2957 : RawRowAt 2957 := by
  change RawRowCertificate (⟨2957,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2957,by decide⟩ : ProductId) (⟨2069,by decide⟩ : ParentId) (⟨6,by decide⟩ : PackedState)
    [⟨2958,by decide⟩,⟨2236,by decide⟩] [⟨2235,by decide⟩,⟨2236,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2958,by decide⟩ : ProductId) (⟨2235,by decide⟩ : ParentId) (⟨6,by decide⟩ : PackedState) (⟨203,by decide⟩ : PackedState)
      (boundaryObservation boundary60) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2236,by decide⟩ : ProductId) (⟨2236,by decide⟩ : ParentId) (⟨6,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary61) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2957

namespace Row2958

private theorem source_payload : productPayload (⟨2958,by decide⟩ : ProductId)=
    (⟨2235,by decide⟩,⟨203,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2235,by decide⟩ : ParentId)=
    [⟨2736,by decide⟩,⟨2737,by decide⟩,⟨2738,by decide⟩,⟨2739,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2958,by decide⟩ : ProductId)=
    [⟨2736,by decide⟩,⟨2737,by decide⟩,⟨2959,by decide⟩,⟨2739,by decide⟩] := rfl

private def boundary96 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private theorem target_last_0 : parentHistory (⟨2736,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨96,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2736,by decide⟩ : ParentId)=boundaryObservation boundary96 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_96
private theorem target_payload_0 : productPayload (⟨2736,by decide⟩ : ProductId)=
    (⟨2736,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨203,by decide⟩ : PackedState) (boundaryObservation boundary96) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨203,by decide⟩ : PackedState) (boundaryObservation boundary96)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2737,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨98,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2737,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_98
private theorem target_payload_1 : productPayload (⟨2737,by decide⟩ : ProductId)=
    (⟨2737,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨203,by decide⟩ : PackedState) (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨203,by decide⟩ : PackedState) (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2738,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨100,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2738,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_100
private theorem target_payload_2 : productPayload (⟨2959,by decide⟩ : ProductId)=
    (⟨2738,by decide⟩,⟨400,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨203,by decide⟩ : PackedState) (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨203,by decide⟩ : PackedState) (boundaryObservation boundary100)=(⟨400,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_3 : parentHistory (⟨2739,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨103,by decide⟩ : BaseId) := rfl
private theorem target_observation_3 : finalObservation (⟨2739,by decide⟩ : ParentId)=boundaryObservation boundary103 :=
  final_observation_of_lookups _ _ _ target_last_3 boundary_103
private theorem target_payload_3 : productPayload (⟨2739,by decide⟩ : ProductId)=
    (⟨2739,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_3 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨203,by decide⟩ : PackedState) (boundaryObservation boundary103) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨203,by decide⟩ : PackedState) (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2958 : RawRowAt 2958 := by
  change RawRowCertificate (⟨2958,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2958,by decide⟩ : ProductId) (⟨2235,by decide⟩ : ParentId) (⟨203,by decide⟩ : PackedState)
    [⟨2736,by decide⟩,⟨2737,by decide⟩,⟨2959,by decide⟩,⟨2739,by decide⟩] [⟨2736,by decide⟩,⟨2737,by decide⟩,⟨2738,by decide⟩,⟨2739,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2736,by decide⟩ : ProductId) (⟨2736,by decide⟩ : ParentId) (⟨203,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary96) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2737,by decide⟩ : ProductId) (⟨2737,by decide⟩ : ParentId) (⟨203,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2959,by decide⟩ : ProductId) (⟨2738,by decide⟩ : ParentId) (⟨203,by decide⟩ : PackedState) (⟨400,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_2 target_observation_2 transition_2)
    (LocalRows.cons (pair_of_lookups
      (⟨2739,by decide⟩ : ProductId) (⟨2739,by decide⟩ : ParentId) (⟨203,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary103) target_payload_3 target_observation_3 transition_3)
    LocalRows.nil)))

end Row2958

namespace Row2959

private theorem source_payload : productPayload (⟨2959,by decide⟩ : ProductId)=
    (⟨2738,by decide⟩,⟨400,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2738,by decide⟩ : ParentId)=
    [⟨2,by decide⟩,⟨3,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2959,by decide⟩ : ProductId)=
    [⟨2960,by decide⟩,⟨3,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨2,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨2960,by decide⟩ : ProductId)=
    (⟨2,by decide⟩,⟨597,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨400,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨400,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨597,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨3,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨3,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨3,by decide⟩ : ProductId)=
    (⟨3,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨400,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨400,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2959 : RawRowAt 2959 := by
  change RawRowCertificate (⟨2959,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2959,by decide⟩ : ProductId) (⟨2738,by decide⟩ : ParentId) (⟨400,by decide⟩ : PackedState)
    [⟨2960,by decide⟩,⟨3,by decide⟩] [⟨2,by decide⟩,⟨3,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2960,by decide⟩ : ProductId) (⟨2,by decide⟩ : ParentId) (⟨400,by decide⟩ : PackedState) (⟨597,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨3,by decide⟩ : ProductId) (⟨3,by decide⟩ : ParentId) (⟨400,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2959

theorem certified : RowBlock 184 := by
  change ∀ i : Fin 16, RawRowAt (2944+i.val)
  exact Fin.cases (Row2944.row_at_2944)
    (Fin.cases (Row2945.row_at_2945)
    (Fin.cases (Row2946.row_at_2946)
    (Fin.cases (Row2947.row_at_2947)
    (Fin.cases (Row2948.row_at_2948)
    (Fin.cases (Row2949.row_at_2949)
    (Fin.cases (Row2950.row_at_2950)
    (Fin.cases (Row2951.row_at_2951)
    (Fin.cases (Row2952.row_at_2952)
    (Fin.cases (Row2953.row_at_2953)
    (Fin.cases (Row2954.row_at_2954)
    (Fin.cases (Row2955.row_at_2955)
    (Fin.cases (Row2956.row_at_2956)
    (Fin.cases (Row2957.row_at_2957)
    (Fin.cases (Row2958.row_at_2958)
    (Fin.cases (Row2959.row_at_2959)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block184.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block184

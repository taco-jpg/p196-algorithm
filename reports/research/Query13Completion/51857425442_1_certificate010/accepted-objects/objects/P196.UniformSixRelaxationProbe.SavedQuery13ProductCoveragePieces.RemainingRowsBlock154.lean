import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2464 through 2479. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block154

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2464

private theorem source_payload : productPayload (⟨2464,by decide⟩ : ProductId)=
    (⟨2464,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2464,by decide⟩ : ParentId)=
    [⟨2853,by decide⟩,⟨2854,by decide⟩,⟨2855,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2464,by decide⟩ : ProductId)=
    [⟨2853,by decide⟩,⟨2854,by decide⟩,⟨2855,by decide⟩] := rfl

private def boundary107 : Boundary :=
  ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary :=
  ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary :=
  ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private theorem target_last_0 : parentHistory (⟨2853,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨107,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2853,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_107
private theorem target_payload_0 : productPayload (⟨2853,by decide⟩ : ProductId)=
    (⟨2853,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2854,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨108,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2854,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_108
private theorem target_payload_1 : productPayload (⟨2854,by decide⟩ : ProductId)=
    (⟨2854,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2855,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨109,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2855,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_109
private theorem target_payload_2 : productPayload (⟨2855,by decide⟩ : ProductId)=
    (⟨2855,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2464 : RawRowAt 2464 := by
  change RawRowCertificate (⟨2464,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2464,by decide⟩ : ProductId) (⟨2464,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2853,by decide⟩,⟨2854,by decide⟩,⟨2855,by decide⟩] [⟨2853,by decide⟩,⟨2854,by decide⟩,⟨2855,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2853,by decide⟩ : ProductId) (⟨2853,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2854,by decide⟩ : ProductId) (⟨2854,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2855,by decide⟩ : ProductId) (⟨2855,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2464

namespace Row2465

private theorem source_payload : productPayload (⟨2465,by decide⟩ : ProductId)=
    (⟨2465,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2465,by decide⟩ : ParentId)=
    [⟨2707,by decide⟩,⟨2708,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2465,by decide⟩ : ProductId)=
    [⟨2707,by decide⟩,⟨2708,by decide⟩] := rfl

private def boundary94 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_94 : row (⟨94,by decide⟩ : BaseId)=boundary94 := rfl

private def boundary97 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_97 : row (⟨97,by decide⟩ : BaseId)=boundary97 := rfl

private theorem target_last_0 : parentHistory (⟨2707,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨94,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2707,by decide⟩ : ParentId)=boundaryObservation boundary94 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_94
private theorem target_payload_0 : productPayload (⟨2707,by decide⟩ : ProductId)=
    (⟨2707,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary94) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary94)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2708,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨97,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2708,by decide⟩ : ParentId)=boundaryObservation boundary97 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_97
private theorem target_payload_1 : productPayload (⟨2708,by decide⟩ : ProductId)=
    (⟨2708,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary97) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary97)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2465 : RawRowAt 2465 := by
  change RawRowCertificate (⟨2465,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2465,by decide⟩ : ProductId) (⟨2465,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2707,by decide⟩,⟨2708,by decide⟩] [⟨2707,by decide⟩,⟨2708,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2707,by decide⟩ : ProductId) (⟨2707,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary94) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2708,by decide⟩ : ProductId) (⟨2708,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2465

namespace Row2466

private theorem source_payload : productPayload (⟨2466,by decide⟩ : ProductId)=
    (⟨2466,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2466,by decide⟩ : ParentId)=
    [⟨2709,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2466,by decide⟩ : ProductId)=
    [⟨2709,by decide⟩] := rfl

private def boundary97 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_97 : row (⟨97,by decide⟩ : BaseId)=boundary97 := rfl

private theorem target_last_0 : parentHistory (⟨2709,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨97,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2709,by decide⟩ : ParentId)=boundaryObservation boundary97 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_97
private theorem target_payload_0 : productPayload (⟨2709,by decide⟩ : ProductId)=
    (⟨2709,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary97) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary97)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2466 : RawRowAt 2466 := by
  change RawRowCertificate (⟨2466,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2466,by decide⟩ : ProductId) (⟨2466,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2709,by decide⟩] [⟨2709,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2709,by decide⟩ : ProductId) (⟨2709,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2466

namespace Row2467

private theorem source_payload : productPayload (⟨2467,by decide⟩ : ProductId)=
    (⟨2467,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2467,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2467,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2467 : RawRowAt 2467 := by
  change RawRowCertificate (⟨2467,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2467,by decide⟩ : ProductId) (⟨2467,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2467

namespace Row2468

private theorem source_payload : productPayload (⟨2468,by decide⟩ : ProductId)=
    (⟨2468,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2468,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2468,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2468 : RawRowAt 2468 := by
  change RawRowCertificate (⟨2468,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2468,by decide⟩ : ProductId) (⟨2468,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2468

namespace Row2469

private theorem source_payload : productPayload (⟨2469,by decide⟩ : ProductId)=
    (⟨2469,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2469,by decide⟩ : ParentId)=
    [⟨2722,by decide⟩,⟨2723,by decide⟩,⟨2724,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2469,by decide⟩ : ProductId)=
    [⟨2722,by decide⟩,⟨2723,by decide⟩,⟨2724,by decide⟩] := rfl

private def boundary107 : Boundary :=
  ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary :=
  ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary :=
  ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private theorem target_last_0 : parentHistory (⟨2722,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨107,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2722,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_107
private theorem target_payload_0 : productPayload (⟨2722,by decide⟩ : ProductId)=
    (⟨2722,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2723,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨108,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2723,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_108
private theorem target_payload_1 : productPayload (⟨2723,by decide⟩ : ProductId)=
    (⟨2723,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2724,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨109,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2724,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_109
private theorem target_payload_2 : productPayload (⟨2724,by decide⟩ : ProductId)=
    (⟨2724,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2469 : RawRowAt 2469 := by
  change RawRowCertificate (⟨2469,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2469,by decide⟩ : ProductId) (⟨2469,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2722,by decide⟩,⟨2723,by decide⟩,⟨2724,by decide⟩] [⟨2722,by decide⟩,⟨2723,by decide⟩,⟨2724,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2722,by decide⟩ : ProductId) (⟨2722,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2723,by decide⟩ : ProductId) (⟨2723,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2724,by decide⟩ : ProductId) (⟨2724,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2469

namespace Row2470

private theorem source_payload : productPayload (⟨2470,by decide⟩ : ProductId)=
    (⟨2470,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2470,by decide⟩ : ParentId)=
    [⟨2725,by decide⟩,⟨2726,by decide⟩,⟨2727,by decide⟩,⟨2728,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2470,by decide⟩ : ProductId)=
    [⟨2725,by decide⟩,⟨2726,by decide⟩,⟨2727,by decide⟩,⟨2728,by decide⟩] := rfl

private def boundary107 : Boundary :=
  ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary :=
  ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary :=
  ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private def boundary110 : Boundary :=
  ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private theorem target_last_0 : parentHistory (⟨2725,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨107,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2725,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_107
private theorem target_payload_0 : productPayload (⟨2725,by decide⟩ : ProductId)=
    (⟨2725,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2726,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨108,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2726,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_108
private theorem target_payload_1 : productPayload (⟨2726,by decide⟩ : ProductId)=
    (⟨2726,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2727,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨109,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2727,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_109
private theorem target_payload_2 : productPayload (⟨2727,by decide⟩ : ProductId)=
    (⟨2727,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_3 : parentHistory (⟨2728,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨110,by decide⟩ : BaseId) := rfl
private theorem target_observation_3 : finalObservation (⟨2728,by decide⟩ : ParentId)=boundaryObservation boundary110 :=
  final_observation_of_lookups _ _ _ target_last_3 boundary_110
private theorem target_payload_3 : productPayload (⟨2728,by decide⟩ : ProductId)=
    (⟨2728,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_3 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary110) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2470 : RawRowAt 2470 := by
  change RawRowCertificate (⟨2470,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2470,by decide⟩ : ProductId) (⟨2470,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2725,by decide⟩,⟨2726,by decide⟩,⟨2727,by decide⟩,⟨2728,by decide⟩] [⟨2725,by decide⟩,⟨2726,by decide⟩,⟨2727,by decide⟩,⟨2728,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2725,by decide⟩ : ProductId) (⟨2725,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2726,by decide⟩ : ProductId) (⟨2726,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2727,by decide⟩ : ProductId) (⟨2727,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2 target_observation_2 transition_2)
    (LocalRows.cons (pair_of_lookups
      (⟨2728,by decide⟩ : ProductId) (⟨2728,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110) target_payload_3 target_observation_3 transition_3)
    LocalRows.nil)))

end Row2470

namespace Row2471

private theorem source_payload : productPayload (⟨2471,by decide⟩ : ProductId)=
    (⟨2471,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2471,by decide⟩ : ParentId)=
    [⟨2729,by decide⟩,⟨2730,by decide⟩,⟨2731,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2471,by decide⟩ : ProductId)=
    [⟨2729,by decide⟩,⟨2730,by decide⟩,⟨2731,by decide⟩] := rfl

private def boundary107 : Boundary :=
  ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary :=
  ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary :=
  ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private theorem target_last_0 : parentHistory (⟨2729,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨107,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2729,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_107
private theorem target_payload_0 : productPayload (⟨2729,by decide⟩ : ProductId)=
    (⟨2729,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2730,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨108,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2730,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_108
private theorem target_payload_1 : productPayload (⟨2730,by decide⟩ : ProductId)=
    (⟨2730,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2731,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨109,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2731,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_109
private theorem target_payload_2 : productPayload (⟨2731,by decide⟩ : ProductId)=
    (⟨2731,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2471 : RawRowAt 2471 := by
  change RawRowCertificate (⟨2471,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2471,by decide⟩ : ProductId) (⟨2471,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2729,by decide⟩,⟨2730,by decide⟩,⟨2731,by decide⟩] [⟨2729,by decide⟩,⟨2730,by decide⟩,⟨2731,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2729,by decide⟩ : ProductId) (⟨2729,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2730,by decide⟩ : ProductId) (⟨2730,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2731,by decide⟩ : ProductId) (⟨2731,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2471

namespace Row2472

private theorem source_payload : productPayload (⟨2472,by decide⟩ : ProductId)=
    (⟨2472,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2472,by decide⟩ : ParentId)=
    [⟨2732,by decide⟩,⟨2733,by decide⟩,⟨2734,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2472,by decide⟩ : ProductId)=
    [⟨2732,by decide⟩,⟨2733,by decide⟩,⟨2734,by decide⟩] := rfl

private def boundary107 : Boundary :=
  ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary :=
  ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary :=
  ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private theorem target_last_0 : parentHistory (⟨2732,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨107,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2732,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_107
private theorem target_payload_0 : productPayload (⟨2732,by decide⟩ : ProductId)=
    (⟨2732,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2733,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨108,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2733,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_108
private theorem target_payload_1 : productPayload (⟨2733,by decide⟩ : ProductId)=
    (⟨2733,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2734,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨109,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2734,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_109
private theorem target_payload_2 : productPayload (⟨2734,by decide⟩ : ProductId)=
    (⟨2734,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2472 : RawRowAt 2472 := by
  change RawRowCertificate (⟨2472,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2472,by decide⟩ : ProductId) (⟨2472,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2732,by decide⟩,⟨2733,by decide⟩,⟨2734,by decide⟩] [⟨2732,by decide⟩,⟨2733,by decide⟩,⟨2734,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2732,by decide⟩ : ProductId) (⟨2732,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2733,by decide⟩ : ProductId) (⟨2733,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2734,by decide⟩ : ProductId) (⟨2734,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2472

namespace Row2473

private theorem source_payload : productPayload (⟨2473,by decide⟩ : ProductId)=
    (⟨2473,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2473,by decide⟩ : ParentId)=
    [⟨2729,by decide⟩,⟨2730,by decide⟩,⟨2731,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2473,by decide⟩ : ProductId)=
    [⟨2729,by decide⟩,⟨2730,by decide⟩,⟨2731,by decide⟩] := rfl

private def boundary107 : Boundary :=
  ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary :=
  ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary :=
  ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private theorem target_last_0 : parentHistory (⟨2729,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨107,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2729,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_107
private theorem target_payload_0 : productPayload (⟨2729,by decide⟩ : ProductId)=
    (⟨2729,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2730,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨108,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2730,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_108
private theorem target_payload_1 : productPayload (⟨2730,by decide⟩ : ProductId)=
    (⟨2730,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2731,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨109,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2731,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_109
private theorem target_payload_2 : productPayload (⟨2731,by decide⟩ : ProductId)=
    (⟨2731,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2473 : RawRowAt 2473 := by
  change RawRowCertificate (⟨2473,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2473,by decide⟩ : ProductId) (⟨2473,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2729,by decide⟩,⟨2730,by decide⟩,⟨2731,by decide⟩] [⟨2729,by decide⟩,⟨2730,by decide⟩,⟨2731,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2729,by decide⟩ : ProductId) (⟨2729,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2730,by decide⟩ : ProductId) (⟨2730,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2731,by decide⟩ : ProductId) (⟨2731,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2473

namespace Row2474

private theorem source_payload : productPayload (⟨2474,by decide⟩ : ProductId)=
    (⟨2474,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2474,by decide⟩ : ParentId)=
    [⟨2732,by decide⟩,⟨2733,by decide⟩,⟨2734,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2474,by decide⟩ : ProductId)=
    [⟨2732,by decide⟩,⟨2733,by decide⟩,⟨2734,by decide⟩] := rfl

private def boundary107 : Boundary :=
  ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary108 : Boundary :=
  ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary109 : Boundary :=
  ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private theorem target_last_0 : parentHistory (⟨2732,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨107,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2732,by decide⟩ : ParentId)=boundaryObservation boundary107 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_107
private theorem target_payload_0 : productPayload (⟨2732,by decide⟩ : ProductId)=
    (⟨2732,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2733,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨108,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2733,by decide⟩ : ParentId)=boundaryObservation boundary108 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_108
private theorem target_payload_1 : productPayload (⟨2733,by decide⟩ : ProductId)=
    (⟨2733,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2734,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨109,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2734,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_109
private theorem target_payload_2 : productPayload (⟨2734,by decide⟩ : ProductId)=
    (⟨2734,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2474 : RawRowAt 2474 := by
  change RawRowCertificate (⟨2474,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2474,by decide⟩ : ProductId) (⟨2474,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2732,by decide⟩,⟨2733,by decide⟩,⟨2734,by decide⟩] [⟨2732,by decide⟩,⟨2733,by decide⟩,⟨2734,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2732,by decide⟩ : ProductId) (⟨2732,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2733,by decide⟩ : ProductId) (⟨2733,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2734,by decide⟩ : ProductId) (⟨2734,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2474

namespace Row2475

private theorem source_payload : productPayload (⟨2475,by decide⟩ : ProductId)=
    (⟨2475,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2475,by decide⟩ : ParentId)=
    [⟨130,by decide⟩,⟨131,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2475,by decide⟩ : ProductId)=
    [⟨130,by decide⟩,⟨131,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨130,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨130,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨130,by decide⟩ : ProductId)=
    (⟨130,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨131,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨131,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨131,by decide⟩ : ProductId)=
    (⟨131,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2475 : RawRowAt 2475 := by
  change RawRowCertificate (⟨2475,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2475,by decide⟩ : ProductId) (⟨2475,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨130,by decide⟩,⟨131,by decide⟩] [⟨130,by decide⟩,⟨131,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨130,by decide⟩ : ProductId) (⟨130,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨131,by decide⟩ : ProductId) (⟨131,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2475

namespace Row2476

private theorem source_payload : productPayload (⟨2476,by decide⟩ : ProductId)=
    (⟨2476,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2476,by decide⟩ : ParentId)=
    [⟨132,by decide⟩,⟨133,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2476,by decide⟩ : ProductId)=
    [⟨132,by decide⟩,⟨133,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨132,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨132,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨132,by decide⟩ : ProductId)=
    (⟨132,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨133,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨133,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨133,by decide⟩ : ProductId)=
    (⟨133,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2476 : RawRowAt 2476 := by
  change RawRowCertificate (⟨2476,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2476,by decide⟩ : ProductId) (⟨2476,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨132,by decide⟩,⟨133,by decide⟩] [⟨132,by decide⟩,⟨133,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨132,by decide⟩ : ProductId) (⟨132,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨133,by decide⟩ : ProductId) (⟨133,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2476

namespace Row2477

private theorem source_payload : productPayload (⟨2477,by decide⟩ : ProductId)=
    (⟨2477,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2477,by decide⟩ : ParentId)=
    [⟨134,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2477,by decide⟩ : ProductId)=
    [⟨134,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨134,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨134,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨134,by decide⟩ : ProductId)=
    (⟨134,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2477 : RawRowAt 2477 := by
  change RawRowCertificate (⟨2477,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2477,by decide⟩ : ProductId) (⟨2477,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨134,by decide⟩] [⟨134,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨134,by decide⟩ : ProductId) (⟨134,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2477

namespace Row2478

private theorem source_payload : productPayload (⟨2478,by decide⟩ : ProductId)=
    (⟨2478,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2478,by decide⟩ : ParentId)=
    [⟨135,by decide⟩,⟨136,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2478,by decide⟩ : ProductId)=
    [⟨135,by decide⟩,⟨136,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨135,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨135,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨135,by decide⟩ : ProductId)=
    (⟨135,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨136,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨136,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨136,by decide⟩ : ProductId)=
    (⟨136,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2478 : RawRowAt 2478 := by
  change RawRowCertificate (⟨2478,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2478,by decide⟩ : ProductId) (⟨2478,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨135,by decide⟩,⟨136,by decide⟩] [⟨135,by decide⟩,⟨136,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨135,by decide⟩ : ProductId) (⟨135,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨136,by decide⟩ : ProductId) (⟨136,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2478

namespace Row2479

private theorem source_payload : productPayload (⟨2479,by decide⟩ : ProductId)=
    (⟨2479,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2479,by decide⟩ : ParentId)=
    [⟨137,by decide⟩,⟨138,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2479,by decide⟩ : ProductId)=
    [⟨137,by decide⟩,⟨138,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨137,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨137,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨137,by decide⟩ : ProductId)=
    (⟨137,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨138,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨138,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨138,by decide⟩ : ProductId)=
    (⟨138,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2479 : RawRowAt 2479 := by
  change RawRowCertificate (⟨2479,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2479,by decide⟩ : ProductId) (⟨2479,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨137,by decide⟩,⟨138,by decide⟩] [⟨137,by decide⟩,⟨138,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨137,by decide⟩ : ProductId) (⟨137,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨138,by decide⟩ : ProductId) (⟨138,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2479

theorem certified : RowBlock 154 := by
  change ∀ i : Fin 16, RawRowAt (2464+i.val)
  exact Fin.cases (Row2464.row_at_2464)
    (Fin.cases (Row2465.row_at_2465)
    (Fin.cases (Row2466.row_at_2466)
    (Fin.cases (Row2467.row_at_2467)
    (Fin.cases (Row2468.row_at_2468)
    (Fin.cases (Row2469.row_at_2469)
    (Fin.cases (Row2470.row_at_2470)
    (Fin.cases (Row2471.row_at_2471)
    (Fin.cases (Row2472.row_at_2472)
    (Fin.cases (Row2473.row_at_2473)
    (Fin.cases (Row2474.row_at_2474)
    (Fin.cases (Row2475.row_at_2475)
    (Fin.cases (Row2476.row_at_2476)
    (Fin.cases (Row2477.row_at_2477)
    (Fin.cases (Row2478.row_at_2478)
    (Fin.cases (Row2479.row_at_2479)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block154.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block154

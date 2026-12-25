import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2576 through 2591. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block161

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2576

private theorem source_payload : productPayload (⟨2576,by decide⟩ : ProductId)=
    (⟨2576,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2576,by decide⟩ : ParentId)=
    [⟨550,by decide⟩,⟨551,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2576,by decide⟩ : ProductId)=
    [⟨550,by decide⟩,⟨551,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨550,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨550,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨550,by decide⟩ : ProductId)=
    (⟨550,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨551,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨551,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨551,by decide⟩ : ProductId)=
    (⟨551,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2576 : RawRowAt 2576 := by
  change RawRowCertificate (⟨2576,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2576,by decide⟩ : ProductId) (⟨2576,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨550,by decide⟩,⟨551,by decide⟩] [⟨550,by decide⟩,⟨551,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨550,by decide⟩ : ProductId) (⟨550,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨551,by decide⟩ : ProductId) (⟨551,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2576

namespace Row2577

private theorem source_payload : productPayload (⟨2577,by decide⟩ : ProductId)=
    (⟨2577,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2577,by decide⟩ : ParentId)=
    [⟨552,by decide⟩,⟨553,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2577,by decide⟩ : ProductId)=
    [⟨552,by decide⟩,⟨553,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨552,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨552,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨552,by decide⟩ : ProductId)=
    (⟨552,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨553,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨553,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨553,by decide⟩ : ProductId)=
    (⟨553,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2577 : RawRowAt 2577 := by
  change RawRowCertificate (⟨2577,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2577,by decide⟩ : ProductId) (⟨2577,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨552,by decide⟩,⟨553,by decide⟩] [⟨552,by decide⟩,⟨553,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨552,by decide⟩ : ProductId) (⟨552,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨553,by decide⟩ : ProductId) (⟨553,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2577

namespace Row2578

private theorem source_payload : productPayload (⟨2578,by decide⟩ : ProductId)=
    (⟨2578,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2578,by decide⟩ : ParentId)=
    [⟨554,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2578,by decide⟩ : ProductId)=
    [⟨554,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨554,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨554,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨554,by decide⟩ : ProductId)=
    (⟨554,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2578 : RawRowAt 2578 := by
  change RawRowCertificate (⟨2578,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2578,by decide⟩ : ProductId) (⟨2578,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨554,by decide⟩] [⟨554,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨554,by decide⟩ : ProductId) (⟨554,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2578

namespace Row2579

private theorem source_payload : productPayload (⟨2579,by decide⟩ : ProductId)=
    (⟨2579,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2579,by decide⟩ : ParentId)=
    [⟨555,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2579,by decide⟩ : ProductId)=
    [⟨555,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨555,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨555,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨555,by decide⟩ : ProductId)=
    (⟨555,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2579 : RawRowAt 2579 := by
  change RawRowCertificate (⟨2579,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2579,by decide⟩ : ProductId) (⟨2579,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨555,by decide⟩] [⟨555,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨555,by decide⟩ : ProductId) (⟨555,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2579

namespace Row2580

private theorem source_payload : productPayload (⟨2580,by decide⟩ : ProductId)=
    (⟨2580,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2580,by decide⟩ : ParentId)=
    [⟨556,by decide⟩,⟨557,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2580,by decide⟩ : ProductId)=
    [⟨556,by decide⟩,⟨557,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨556,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨556,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨556,by decide⟩ : ProductId)=
    (⟨556,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨557,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨557,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨557,by decide⟩ : ProductId)=
    (⟨557,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2580 : RawRowAt 2580 := by
  change RawRowCertificate (⟨2580,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2580,by decide⟩ : ProductId) (⟨2580,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨556,by decide⟩,⟨557,by decide⟩] [⟨556,by decide⟩,⟨557,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨556,by decide⟩ : ProductId) (⟨556,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨557,by decide⟩ : ProductId) (⟨557,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2580

namespace Row2581

private theorem source_payload : productPayload (⟨2581,by decide⟩ : ProductId)=
    (⟨2581,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2581,by decide⟩ : ParentId)=
    [⟨558,by decide⟩,⟨559,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2581,by decide⟩ : ProductId)=
    [⟨558,by decide⟩,⟨559,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨558,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨558,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨558,by decide⟩ : ProductId)=
    (⟨558,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨559,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨559,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨559,by decide⟩ : ProductId)=
    (⟨559,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2581 : RawRowAt 2581 := by
  change RawRowCertificate (⟨2581,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2581,by decide⟩ : ProductId) (⟨2581,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨558,by decide⟩,⟨559,by decide⟩] [⟨558,by decide⟩,⟨559,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨558,by decide⟩ : ProductId) (⟨558,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨559,by decide⟩ : ProductId) (⟨559,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2581

namespace Row2582

private theorem source_payload : productPayload (⟨2582,by decide⟩ : ProductId)=
    (⟨2582,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2582,by decide⟩ : ParentId)=
    [⟨560,by decide⟩,⟨561,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2582,by decide⟩ : ProductId)=
    [⟨560,by decide⟩,⟨561,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨560,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨560,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨560,by decide⟩ : ProductId)=
    (⟨560,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨561,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨561,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨561,by decide⟩ : ProductId)=
    (⟨561,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2582 : RawRowAt 2582 := by
  change RawRowCertificate (⟨2582,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2582,by decide⟩ : ProductId) (⟨2582,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨560,by decide⟩,⟨561,by decide⟩] [⟨560,by decide⟩,⟨561,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨560,by decide⟩ : ProductId) (⟨560,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨561,by decide⟩ : ProductId) (⟨561,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2582

namespace Row2583

private theorem source_payload : productPayload (⟨2583,by decide⟩ : ProductId)=
    (⟨2583,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2583,by decide⟩ : ParentId)=
    [⟨562,by decide⟩,⟨563,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2583,by decide⟩ : ProductId)=
    [⟨562,by decide⟩,⟨563,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨562,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨562,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨562,by decide⟩ : ProductId)=
    (⟨562,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨563,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨563,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨563,by decide⟩ : ProductId)=
    (⟨563,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2583 : RawRowAt 2583 := by
  change RawRowCertificate (⟨2583,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2583,by decide⟩ : ProductId) (⟨2583,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨562,by decide⟩,⟨563,by decide⟩] [⟨562,by decide⟩,⟨563,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨562,by decide⟩ : ProductId) (⟨562,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨563,by decide⟩ : ProductId) (⟨563,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2583

namespace Row2584

private theorem source_payload : productPayload (⟨2584,by decide⟩ : ProductId)=
    (⟨2584,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2584,by decide⟩ : ParentId)=
    [⟨564,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2584,by decide⟩ : ProductId)=
    [⟨564,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨564,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨564,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨564,by decide⟩ : ProductId)=
    (⟨564,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2584 : RawRowAt 2584 := by
  change RawRowCertificate (⟨2584,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2584,by decide⟩ : ProductId) (⟨2584,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨564,by decide⟩] [⟨564,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨564,by decide⟩ : ProductId) (⟨564,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2584

namespace Row2585

private theorem source_payload : productPayload (⟨2585,by decide⟩ : ProductId)=
    (⟨2585,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2585,by decide⟩ : ParentId)=
    [⟨565,by decide⟩,⟨566,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2585,by decide⟩ : ProductId)=
    [⟨565,by decide⟩,⟨566,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨565,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨565,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨565,by decide⟩ : ProductId)=
    (⟨565,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨566,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨566,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨566,by decide⟩ : ProductId)=
    (⟨566,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2585 : RawRowAt 2585 := by
  change RawRowCertificate (⟨2585,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2585,by decide⟩ : ProductId) (⟨2585,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨565,by decide⟩,⟨566,by decide⟩] [⟨565,by decide⟩,⟨566,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨565,by decide⟩ : ProductId) (⟨565,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨566,by decide⟩ : ProductId) (⟨566,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2585

namespace Row2586

private theorem source_payload : productPayload (⟨2586,by decide⟩ : ProductId)=
    (⟨2586,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2586,by decide⟩ : ParentId)=
    [⟨567,by decide⟩,⟨568,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2586,by decide⟩ : ProductId)=
    [⟨567,by decide⟩,⟨568,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨567,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨567,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨567,by decide⟩ : ProductId)=
    (⟨567,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨568,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨568,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨568,by decide⟩ : ProductId)=
    (⟨568,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2586 : RawRowAt 2586 := by
  change RawRowCertificate (⟨2586,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2586,by decide⟩ : ProductId) (⟨2586,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨567,by decide⟩,⟨568,by decide⟩] [⟨567,by decide⟩,⟨568,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨567,by decide⟩ : ProductId) (⟨567,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨568,by decide⟩ : ProductId) (⟨568,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2586

namespace Row2587

private theorem source_payload : productPayload (⟨2587,by decide⟩ : ProductId)=
    (⟨2587,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2587,by decide⟩ : ParentId)=
    [⟨569,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2587,by decide⟩ : ProductId)=
    [⟨569,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨569,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨569,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨569,by decide⟩ : ProductId)=
    (⟨569,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2587 : RawRowAt 2587 := by
  change RawRowCertificate (⟨2587,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2587,by decide⟩ : ProductId) (⟨2587,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨569,by decide⟩] [⟨569,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨569,by decide⟩ : ProductId) (⟨569,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2587

namespace Row2588

private theorem source_payload : productPayload (⟨2588,by decide⟩ : ProductId)=
    (⟨2588,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2588,by decide⟩ : ParentId)=
    [⟨570,by decide⟩,⟨571,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2588,by decide⟩ : ProductId)=
    [⟨570,by decide⟩,⟨571,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨570,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨570,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨570,by decide⟩ : ProductId)=
    (⟨570,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨571,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨571,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨571,by decide⟩ : ProductId)=
    (⟨571,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2588 : RawRowAt 2588 := by
  change RawRowCertificate (⟨2588,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2588,by decide⟩ : ProductId) (⟨2588,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨570,by decide⟩,⟨571,by decide⟩] [⟨570,by decide⟩,⟨571,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨570,by decide⟩ : ProductId) (⟨570,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨571,by decide⟩ : ProductId) (⟨571,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2588

namespace Row2589

private theorem source_payload : productPayload (⟨2589,by decide⟩ : ProductId)=
    (⟨2589,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2589,by decide⟩ : ParentId)=
    [⟨572,by decide⟩,⟨573,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2589,by decide⟩ : ProductId)=
    [⟨572,by decide⟩,⟨573,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨572,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨572,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨572,by decide⟩ : ProductId)=
    (⟨572,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨573,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨573,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨573,by decide⟩ : ProductId)=
    (⟨573,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2589 : RawRowAt 2589 := by
  change RawRowCertificate (⟨2589,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2589,by decide⟩ : ProductId) (⟨2589,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨572,by decide⟩,⟨573,by decide⟩] [⟨572,by decide⟩,⟨573,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨572,by decide⟩ : ProductId) (⟨572,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨573,by decide⟩ : ProductId) (⟨573,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2589

namespace Row2590

private theorem source_payload : productPayload (⟨2590,by decide⟩ : ProductId)=
    (⟨2590,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2590,by decide⟩ : ParentId)=
    [⟨574,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2590,by decide⟩ : ProductId)=
    [⟨574,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨574,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨574,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨574,by decide⟩ : ProductId)=
    (⟨574,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2590 : RawRowAt 2590 := by
  change RawRowCertificate (⟨2590,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2590,by decide⟩ : ProductId) (⟨2590,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨574,by decide⟩] [⟨574,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨574,by decide⟩ : ProductId) (⟨574,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2590

namespace Row2591

private theorem source_payload : productPayload (⟨2591,by decide⟩ : ProductId)=
    (⟨2591,by decide⟩,⟨2,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2591,by decide⟩ : ParentId)=
    [⟨575,by decide⟩,⟨576,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2591,by decide⟩ : ProductId)=
    [⟨575,by decide⟩,⟨576,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨575,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨575,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨575,by decide⟩ : ProductId)=
    (⟨575,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨576,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨576,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨576,by decide⟩ : ProductId)=
    (⟨576,by decide⟩,⟨3,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨3,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2591 : RawRowAt 2591 := by
  change RawRowCertificate (⟨2591,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2591,by decide⟩ : ProductId) (⟨2591,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState)
    [⟨575,by decide⟩,⟨576,by decide⟩] [⟨575,by decide⟩,⟨576,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨575,by decide⟩ : ProductId) (⟨575,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨576,by decide⟩ : ProductId) (⟨576,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState) (⟨3,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2591

theorem certified : RowBlock 161 := by
  change ∀ i : Fin 16, RawRowAt (2576+i.val)
  exact Fin.cases (Row2576.row_at_2576)
    (Fin.cases (Row2577.row_at_2577)
    (Fin.cases (Row2578.row_at_2578)
    (Fin.cases (Row2579.row_at_2579)
    (Fin.cases (Row2580.row_at_2580)
    (Fin.cases (Row2581.row_at_2581)
    (Fin.cases (Row2582.row_at_2582)
    (Fin.cases (Row2583.row_at_2583)
    (Fin.cases (Row2584.row_at_2584)
    (Fin.cases (Row2585.row_at_2585)
    (Fin.cases (Row2586.row_at_2586)
    (Fin.cases (Row2587.row_at_2587)
    (Fin.cases (Row2588.row_at_2588)
    (Fin.cases (Row2589.row_at_2589)
    (Fin.cases (Row2590.row_at_2590)
    (Fin.cases (Row2591.row_at_2591)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block161.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block161

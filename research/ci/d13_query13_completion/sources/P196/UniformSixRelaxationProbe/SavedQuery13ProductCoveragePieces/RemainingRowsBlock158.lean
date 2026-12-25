import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2528 through 2543. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block158

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2528

private theorem source_payload : productPayload (⟨2528,by decide⟩ : ProductId)=
    (⟨2528,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2528,by decide⟩ : ParentId)=
    [⟨258,by decide⟩,⟨259,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2528,by decide⟩ : ProductId)=
    [⟨258,by decide⟩,⟨259,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨258,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨258,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨258,by decide⟩ : ProductId)=
    (⟨258,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨259,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨259,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨259,by decide⟩ : ProductId)=
    (⟨259,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2528 : RawRowAt 2528 := by
  change RawRowCertificate (⟨2528,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2528,by decide⟩ : ProductId) (⟨2528,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨258,by decide⟩,⟨259,by decide⟩] [⟨258,by decide⟩,⟨259,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨258,by decide⟩ : ProductId) (⟨258,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨259,by decide⟩ : ProductId) (⟨259,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2528

namespace Row2529

private theorem source_payload : productPayload (⟨2529,by decide⟩ : ProductId)=
    (⟨2529,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2529,by decide⟩ : ParentId)=
    [⟨260,by decide⟩,⟨261,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2529,by decide⟩ : ProductId)=
    [⟨260,by decide⟩,⟨261,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨260,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨260,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨260,by decide⟩ : ProductId)=
    (⟨260,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨261,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨261,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨261,by decide⟩ : ProductId)=
    (⟨261,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2529 : RawRowAt 2529 := by
  change RawRowCertificate (⟨2529,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2529,by decide⟩ : ProductId) (⟨2529,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨260,by decide⟩,⟨261,by decide⟩] [⟨260,by decide⟩,⟨261,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨260,by decide⟩ : ProductId) (⟨260,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨261,by decide⟩ : ProductId) (⟨261,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2529

namespace Row2530

private theorem source_payload : productPayload (⟨2530,by decide⟩ : ProductId)=
    (⟨2530,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2530,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2530,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2530 : RawRowAt 2530 := by
  change RawRowCertificate (⟨2530,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2530,by decide⟩ : ProductId) (⟨2530,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2530

namespace Row2531

private theorem source_payload : productPayload (⟨2531,by decide⟩ : ProductId)=
    (⟨2531,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2531,by decide⟩ : ParentId)=
    [⟨262,by decide⟩,⟨263,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2531,by decide⟩ : ProductId)=
    [⟨262,by decide⟩,⟨263,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨262,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨262,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨262,by decide⟩ : ProductId)=
    (⟨262,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨263,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨263,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨263,by decide⟩ : ProductId)=
    (⟨263,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2531 : RawRowAt 2531 := by
  change RawRowCertificate (⟨2531,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2531,by decide⟩ : ProductId) (⟨2531,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨262,by decide⟩,⟨263,by decide⟩] [⟨262,by decide⟩,⟨263,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨262,by decide⟩ : ProductId) (⟨262,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨263,by decide⟩ : ProductId) (⟨263,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2531

namespace Row2532

private theorem source_payload : productPayload (⟨2532,by decide⟩ : ProductId)=
    (⟨2532,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2532,by decide⟩ : ParentId)=
    [⟨264,by decide⟩,⟨265,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2532,by decide⟩ : ProductId)=
    [⟨264,by decide⟩,⟨265,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨264,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨264,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨264,by decide⟩ : ProductId)=
    (⟨264,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨265,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨265,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨265,by decide⟩ : ProductId)=
    (⟨265,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2532 : RawRowAt 2532 := by
  change RawRowCertificate (⟨2532,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2532,by decide⟩ : ProductId) (⟨2532,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨264,by decide⟩,⟨265,by decide⟩] [⟨264,by decide⟩,⟨265,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨264,by decide⟩ : ProductId) (⟨264,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨265,by decide⟩ : ProductId) (⟨265,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2532

namespace Row2533

private theorem source_payload : productPayload (⟨2533,by decide⟩ : ProductId)=
    (⟨2533,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2533,by decide⟩ : ParentId)=
    [⟨266,by decide⟩,⟨267,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2533,by decide⟩ : ProductId)=
    [⟨266,by decide⟩,⟨267,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨266,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨266,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨266,by decide⟩ : ProductId)=
    (⟨266,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨267,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨267,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨267,by decide⟩ : ProductId)=
    (⟨267,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2533 : RawRowAt 2533 := by
  change RawRowCertificate (⟨2533,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2533,by decide⟩ : ProductId) (⟨2533,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨266,by decide⟩,⟨267,by decide⟩] [⟨266,by decide⟩,⟨267,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨266,by decide⟩ : ProductId) (⟨266,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨267,by decide⟩ : ProductId) (⟨267,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2533

namespace Row2534

private theorem source_payload : productPayload (⟨2534,by decide⟩ : ProductId)=
    (⟨2534,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2534,by decide⟩ : ParentId)=
    [⟨268,by decide⟩,⟨269,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2534,by decide⟩ : ProductId)=
    [⟨268,by decide⟩,⟨269,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨268,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨268,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨268,by decide⟩ : ProductId)=
    (⟨268,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨269,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨269,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨269,by decide⟩ : ProductId)=
    (⟨269,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2534 : RawRowAt 2534 := by
  change RawRowCertificate (⟨2534,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2534,by decide⟩ : ProductId) (⟨2534,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨268,by decide⟩,⟨269,by decide⟩] [⟨268,by decide⟩,⟨269,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨268,by decide⟩ : ProductId) (⟨268,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨269,by decide⟩ : ProductId) (⟨269,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2534

namespace Row2535

private theorem source_payload : productPayload (⟨2535,by decide⟩ : ProductId)=
    (⟨2535,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2535,by decide⟩ : ParentId)=
    [⟨270,by decide⟩,⟨271,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2535,by decide⟩ : ProductId)=
    [⟨270,by decide⟩,⟨271,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨270,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨270,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨270,by decide⟩ : ProductId)=
    (⟨270,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨271,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨271,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨271,by decide⟩ : ProductId)=
    (⟨271,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2535 : RawRowAt 2535 := by
  change RawRowCertificate (⟨2535,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2535,by decide⟩ : ProductId) (⟨2535,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨270,by decide⟩,⟨271,by decide⟩] [⟨270,by decide⟩,⟨271,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨270,by decide⟩ : ProductId) (⟨270,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨271,by decide⟩ : ProductId) (⟨271,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2535

namespace Row2536

private theorem source_payload : productPayload (⟨2536,by decide⟩ : ProductId)=
    (⟨2536,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2536,by decide⟩ : ParentId)=
    [⟨295,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2536,by decide⟩ : ProductId)=
    [⟨295,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨295,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨295,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨295,by decide⟩ : ProductId)=
    (⟨295,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2536 : RawRowAt 2536 := by
  change RawRowCertificate (⟨2536,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2536,by decide⟩ : ProductId) (⟨2536,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨295,by decide⟩] [⟨295,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨295,by decide⟩ : ProductId) (⟨295,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2536

namespace Row2537

private theorem source_payload : productPayload (⟨2537,by decide⟩ : ProductId)=
    (⟨2537,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2537,by decide⟩ : ParentId)=
    [⟨296,by decide⟩,⟨297,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2537,by decide⟩ : ProductId)=
    [⟨296,by decide⟩,⟨297,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨296,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨296,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨296,by decide⟩ : ProductId)=
    (⟨296,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨297,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨297,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨297,by decide⟩ : ProductId)=
    (⟨297,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2537 : RawRowAt 2537 := by
  change RawRowCertificate (⟨2537,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2537,by decide⟩ : ProductId) (⟨2537,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨296,by decide⟩,⟨297,by decide⟩] [⟨296,by decide⟩,⟨297,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨296,by decide⟩ : ProductId) (⟨296,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨297,by decide⟩ : ProductId) (⟨297,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2537

namespace Row2538

private theorem source_payload : productPayload (⟨2538,by decide⟩ : ProductId)=
    (⟨2538,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2538,by decide⟩ : ParentId)=
    [⟨298,by decide⟩,⟨299,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2538,by decide⟩ : ProductId)=
    [⟨298,by decide⟩,⟨299,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨298,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨298,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨298,by decide⟩ : ProductId)=
    (⟨298,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨299,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨299,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨299,by decide⟩ : ProductId)=
    (⟨299,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2538 : RawRowAt 2538 := by
  change RawRowCertificate (⟨2538,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2538,by decide⟩ : ProductId) (⟨2538,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨298,by decide⟩,⟨299,by decide⟩] [⟨298,by decide⟩,⟨299,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨298,by decide⟩ : ProductId) (⟨298,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨299,by decide⟩ : ProductId) (⟨299,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2538

namespace Row2539

private theorem source_payload : productPayload (⟨2539,by decide⟩ : ProductId)=
    (⟨2539,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2539,by decide⟩ : ParentId)=
    [⟨300,by decide⟩,⟨301,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2539,by decide⟩ : ProductId)=
    [⟨300,by decide⟩,⟨301,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨300,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨300,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨300,by decide⟩ : ProductId)=
    (⟨300,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨301,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨301,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨301,by decide⟩ : ProductId)=
    (⟨301,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2539 : RawRowAt 2539 := by
  change RawRowCertificate (⟨2539,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2539,by decide⟩ : ProductId) (⟨2539,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨300,by decide⟩,⟨301,by decide⟩] [⟨300,by decide⟩,⟨301,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨300,by decide⟩ : ProductId) (⟨300,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨301,by decide⟩ : ProductId) (⟨301,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2539

namespace Row2540

private theorem source_payload : productPayload (⟨2540,by decide⟩ : ProductId)=
    (⟨2540,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2540,by decide⟩ : ParentId)=
    [⟨302,by decide⟩,⟨303,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2540,by decide⟩ : ProductId)=
    [⟨302,by decide⟩,⟨303,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨302,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨302,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨302,by decide⟩ : ProductId)=
    (⟨302,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨303,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨303,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨303,by decide⟩ : ProductId)=
    (⟨303,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2540 : RawRowAt 2540 := by
  change RawRowCertificate (⟨2540,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2540,by decide⟩ : ProductId) (⟨2540,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨302,by decide⟩,⟨303,by decide⟩] [⟨302,by decide⟩,⟨303,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨302,by decide⟩ : ProductId) (⟨302,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨303,by decide⟩ : ProductId) (⟨303,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2540

namespace Row2541

private theorem source_payload : productPayload (⟨2541,by decide⟩ : ProductId)=
    (⟨2541,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2541,by decide⟩ : ParentId)=
    [⟨304,by decide⟩,⟨305,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2541,by decide⟩ : ProductId)=
    [⟨304,by decide⟩,⟨305,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨304,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨304,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨304,by decide⟩ : ProductId)=
    (⟨304,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨305,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨305,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨305,by decide⟩ : ProductId)=
    (⟨305,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2541 : RawRowAt 2541 := by
  change RawRowCertificate (⟨2541,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2541,by decide⟩ : ProductId) (⟨2541,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨304,by decide⟩,⟨305,by decide⟩] [⟨304,by decide⟩,⟨305,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨304,by decide⟩ : ProductId) (⟨304,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨305,by decide⟩ : ProductId) (⟨305,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2541

namespace Row2542

private theorem source_payload : productPayload (⟨2542,by decide⟩ : ProductId)=
    (⟨2542,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2542,by decide⟩ : ParentId)=
    [⟨306,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2542,by decide⟩ : ProductId)=
    [⟨306,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨306,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨306,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨306,by decide⟩ : ProductId)=
    (⟨306,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2542 : RawRowAt 2542 := by
  change RawRowCertificate (⟨2542,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2542,by decide⟩ : ProductId) (⟨2542,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨306,by decide⟩] [⟨306,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨306,by decide⟩ : ProductId) (⟨306,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2542

namespace Row2543

private theorem source_payload : productPayload (⟨2543,by decide⟩ : ProductId)=
    (⟨2543,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2543,by decide⟩ : ParentId)=
    [⟨307,by decide⟩,⟨308,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2543,by decide⟩ : ProductId)=
    [⟨307,by decide⟩,⟨308,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨307,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨307,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨307,by decide⟩ : ProductId)=
    (⟨307,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨308,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨308,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨308,by decide⟩ : ProductId)=
    (⟨308,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2543 : RawRowAt 2543 := by
  change RawRowCertificate (⟨2543,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2543,by decide⟩ : ProductId) (⟨2543,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨307,by decide⟩,⟨308,by decide⟩] [⟨307,by decide⟩,⟨308,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨307,by decide⟩ : ProductId) (⟨307,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨308,by decide⟩ : ProductId) (⟨308,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2543

theorem certified : RowBlock 158 := by
  change ∀ i : Fin 16, RawRowAt (2528+i.val)
  exact Fin.cases (Row2528.row_at_2528)
    (Fin.cases (Row2529.row_at_2529)
    (Fin.cases (Row2530.row_at_2530)
    (Fin.cases (Row2531.row_at_2531)
    (Fin.cases (Row2532.row_at_2532)
    (Fin.cases (Row2533.row_at_2533)
    (Fin.cases (Row2534.row_at_2534)
    (Fin.cases (Row2535.row_at_2535)
    (Fin.cases (Row2536.row_at_2536)
    (Fin.cases (Row2537.row_at_2537)
    (Fin.cases (Row2538.row_at_2538)
    (Fin.cases (Row2539.row_at_2539)
    (Fin.cases (Row2540.row_at_2540)
    (Fin.cases (Row2541.row_at_2541)
    (Fin.cases (Row2542.row_at_2542)
    (Fin.cases (Row2543.row_at_2543)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block158.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block158

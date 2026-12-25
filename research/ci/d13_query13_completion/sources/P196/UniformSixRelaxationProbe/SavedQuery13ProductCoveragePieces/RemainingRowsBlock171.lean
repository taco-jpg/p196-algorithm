import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2736 through 2751. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block171

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2736

private theorem source_payload : productPayload (⟨2736,by decide⟩ : ProductId)=
    (⟨2736,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2736,by decide⟩ : ParentId)=
    [⟨0,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2736,by decide⟩ : ProductId)=
    [⟨0,by decide⟩] := rfl

private def boundary120 : Boundary :=
  ⟨⟨4,by decide⟩,⟨10,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_120 : row (⟨120,by decide⟩ : BaseId)=boundary120 := rfl

private theorem target_last_0 : parentHistory (⟨0,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨120,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨0,by decide⟩ : ParentId)=boundaryObservation boundary120 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_120
private theorem target_payload_0 : productPayload (⟨0,by decide⟩ : ProductId)=
    (⟨0,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary120) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2736 : RawRowAt 2736 := by
  change RawRowCertificate (⟨2736,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2736,by decide⟩ : ProductId) (⟨2736,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨0,by decide⟩] [⟨0,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨0,by decide⟩ : ProductId) (⟨0,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary120) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2736

namespace Row2737

private theorem source_payload : productPayload (⟨2737,by decide⟩ : ProductId)=
    (⟨2737,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2737,by decide⟩ : ParentId)=
    [⟨1,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2737,by decide⟩ : ProductId)=
    [⟨1,by decide⟩] := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨1,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨1,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_122
private theorem target_payload_0 : productPayload (⟨1,by decide⟩ : ProductId)=
    (⟨1,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2737 : RawRowAt 2737 := by
  change RawRowCertificate (⟨2737,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2737,by decide⟩ : ProductId) (⟨2737,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨1,by decide⟩] [⟨1,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨1,by decide⟩ : ProductId) (⟨1,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2737

namespace Row2738

private theorem source_payload : productPayload (⟨2738,by decide⟩ : ProductId)=
    (⟨2738,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2738,by decide⟩ : ParentId)=
    [⟨2,by decide⟩,⟨3,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2738,by decide⟩ : ProductId)=
    [⟨2,by decide⟩,⟨3,by decide⟩] := rfl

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
private theorem target_payload_0 : productPayload (⟨2,by decide⟩ : ProductId)=
    (⟨2,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨3,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨3,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨3,by decide⟩ : ProductId)=
    (⟨3,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2738 : RawRowAt 2738 := by
  change RawRowCertificate (⟨2738,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2738,by decide⟩ : ProductId) (⟨2738,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨2,by decide⟩,⟨3,by decide⟩] [⟨2,by decide⟩,⟨3,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2,by decide⟩ : ProductId) (⟨2,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨3,by decide⟩ : ProductId) (⟨3,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2738

namespace Row2739

private theorem source_payload : productPayload (⟨2739,by decide⟩ : ProductId)=
    (⟨2739,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2739,by decide⟩ : ParentId)=
    [⟨4,by decide⟩,⟨5,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2739,by decide⟩ : ProductId)=
    [⟨4,by decide⟩,⟨5,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨4,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨4,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨4,by decide⟩ : ProductId)=
    (⟨4,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨5,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨5,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨5,by decide⟩ : ProductId)=
    (⟨5,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2739 : RawRowAt 2739 := by
  change RawRowCertificate (⟨2739,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2739,by decide⟩ : ProductId) (⟨2739,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨4,by decide⟩,⟨5,by decide⟩] [⟨4,by decide⟩,⟨5,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨4,by decide⟩ : ProductId) (⟨4,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨5,by decide⟩ : ProductId) (⟨5,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2739

namespace Row2740

private theorem source_payload : productPayload (⟨2740,by decide⟩ : ProductId)=
    (⟨2740,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2740,by decide⟩ : ParentId)=
    [⟨6,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2740,by decide⟩ : ProductId)=
    [⟨6,by decide⟩] := rfl

private def boundary120 : Boundary :=
  ⟨⟨4,by decide⟩,⟨10,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_120 : row (⟨120,by decide⟩ : BaseId)=boundary120 := rfl

private theorem target_last_0 : parentHistory (⟨6,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨120,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨6,by decide⟩ : ParentId)=boundaryObservation boundary120 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_120
private theorem target_payload_0 : productPayload (⟨6,by decide⟩ : ProductId)=
    (⟨6,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary120) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2740 : RawRowAt 2740 := by
  change RawRowCertificate (⟨2740,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2740,by decide⟩ : ProductId) (⟨2740,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨6,by decide⟩] [⟨6,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨6,by decide⟩ : ProductId) (⟨6,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary120) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2740

namespace Row2741

private theorem source_payload : productPayload (⟨2741,by decide⟩ : ProductId)=
    (⟨2741,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2741,by decide⟩ : ParentId)=
    [⟨7,by decide⟩,⟨8,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2741,by decide⟩ : ProductId)=
    [⟨7,by decide⟩,⟨8,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨7,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨7,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨7,by decide⟩ : ProductId)=
    (⟨7,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨8,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨8,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨8,by decide⟩ : ProductId)=
    (⟨8,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2741 : RawRowAt 2741 := by
  change RawRowCertificate (⟨2741,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2741,by decide⟩ : ProductId) (⟨2741,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨7,by decide⟩,⟨8,by decide⟩] [⟨7,by decide⟩,⟨8,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨7,by decide⟩ : ProductId) (⟨7,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨8,by decide⟩ : ProductId) (⟨8,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2741

namespace Row2742

private theorem source_payload : productPayload (⟨2742,by decide⟩ : ProductId)=
    (⟨2742,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2742,by decide⟩ : ParentId)=
    [⟨9,by decide⟩,⟨10,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2742,by decide⟩ : ProductId)=
    [⟨9,by decide⟩,⟨10,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨9,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨9,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨9,by decide⟩ : ProductId)=
    (⟨9,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨10,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨10,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨10,by decide⟩ : ProductId)=
    (⟨10,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2742 : RawRowAt 2742 := by
  change RawRowCertificate (⟨2742,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2742,by decide⟩ : ProductId) (⟨2742,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨9,by decide⟩,⟨10,by decide⟩] [⟨9,by decide⟩,⟨10,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨9,by decide⟩ : ProductId) (⟨9,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨10,by decide⟩ : ProductId) (⟨10,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2742

namespace Row2743

private theorem source_payload : productPayload (⟨2743,by decide⟩ : ProductId)=
    (⟨2743,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2743,by decide⟩ : ParentId)=
    [⟨11,by decide⟩,⟨12,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2743,by decide⟩ : ProductId)=
    [⟨11,by decide⟩,⟨12,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨11,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨11,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨11,by decide⟩ : ProductId)=
    (⟨11,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨12,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨12,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨12,by decide⟩ : ProductId)=
    (⟨12,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2743 : RawRowAt 2743 := by
  change RawRowCertificate (⟨2743,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2743,by decide⟩ : ProductId) (⟨2743,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨11,by decide⟩,⟨12,by decide⟩] [⟨11,by decide⟩,⟨12,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨11,by decide⟩ : ProductId) (⟨11,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨12,by decide⟩ : ProductId) (⟨12,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2743

namespace Row2744

private theorem source_payload : productPayload (⟨2744,by decide⟩ : ProductId)=
    (⟨2744,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2744,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2744,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2744 : RawRowAt 2744 := by
  change RawRowCertificate (⟨2744,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2744,by decide⟩ : ProductId) (⟨2744,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2744

namespace Row2745

private theorem source_payload : productPayload (⟨2745,by decide⟩ : ProductId)=
    (⟨2745,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2745,by decide⟩ : ParentId)=
    [⟨13,by decide⟩,⟨14,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2745,by decide⟩ : ProductId)=
    [⟨13,by decide⟩,⟨14,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨13,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨13,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨13,by decide⟩ : ProductId)=
    (⟨13,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨14,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨14,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨14,by decide⟩ : ProductId)=
    (⟨14,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2745 : RawRowAt 2745 := by
  change RawRowCertificate (⟨2745,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2745,by decide⟩ : ProductId) (⟨2745,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨13,by decide⟩,⟨14,by decide⟩] [⟨13,by decide⟩,⟨14,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨13,by decide⟩ : ProductId) (⟨13,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨14,by decide⟩ : ProductId) (⟨14,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2745

namespace Row2746

private theorem source_payload : productPayload (⟨2746,by decide⟩ : ProductId)=
    (⟨2746,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2746,by decide⟩ : ParentId)=
    [⟨15,by decide⟩,⟨16,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2746,by decide⟩ : ProductId)=
    [⟨15,by decide⟩,⟨16,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨15,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨15,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨15,by decide⟩ : ProductId)=
    (⟨15,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨16,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨16,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨16,by decide⟩ : ProductId)=
    (⟨16,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2746 : RawRowAt 2746 := by
  change RawRowCertificate (⟨2746,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2746,by decide⟩ : ProductId) (⟨2746,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨15,by decide⟩,⟨16,by decide⟩] [⟨15,by decide⟩,⟨16,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨15,by decide⟩ : ProductId) (⟨15,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨16,by decide⟩ : ProductId) (⟨16,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2746

namespace Row2747

private theorem source_payload : productPayload (⟨2747,by decide⟩ : ProductId)=
    (⟨2747,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2747,by decide⟩ : ParentId)=
    [⟨17,by decide⟩,⟨18,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2747,by decide⟩ : ProductId)=
    [⟨17,by decide⟩,⟨18,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨17,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨17,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨17,by decide⟩ : ProductId)=
    (⟨17,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨18,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨18,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨18,by decide⟩ : ProductId)=
    (⟨18,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2747 : RawRowAt 2747 := by
  change RawRowCertificate (⟨2747,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2747,by decide⟩ : ProductId) (⟨2747,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨17,by decide⟩,⟨18,by decide⟩] [⟨17,by decide⟩,⟨18,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨17,by decide⟩ : ProductId) (⟨17,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨18,by decide⟩ : ProductId) (⟨18,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2747

namespace Row2748

private theorem source_payload : productPayload (⟨2748,by decide⟩ : ProductId)=
    (⟨2748,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2748,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2748,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2748 : RawRowAt 2748 := by
  change RawRowCertificate (⟨2748,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2748,by decide⟩ : ProductId) (⟨2748,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2748

namespace Row2749

private theorem source_payload : productPayload (⟨2749,by decide⟩ : ProductId)=
    (⟨2749,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2749,by decide⟩ : ParentId)=
    [⟨19,by decide⟩,⟨20,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2749,by decide⟩ : ProductId)=
    [⟨19,by decide⟩,⟨20,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨19,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨19,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨19,by decide⟩ : ProductId)=
    (⟨19,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨20,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨20,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨20,by decide⟩ : ProductId)=
    (⟨20,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2749 : RawRowAt 2749 := by
  change RawRowCertificate (⟨2749,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2749,by decide⟩ : ProductId) (⟨2749,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨19,by decide⟩,⟨20,by decide⟩] [⟨19,by decide⟩,⟨20,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨19,by decide⟩ : ProductId) (⟨19,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨20,by decide⟩ : ProductId) (⟨20,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2749

namespace Row2750

private theorem source_payload : productPayload (⟨2750,by decide⟩ : ProductId)=
    (⟨2750,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2750,by decide⟩ : ParentId)=
    [⟨21,by decide⟩,⟨22,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2750,by decide⟩ : ProductId)=
    [⟨21,by decide⟩,⟨22,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨21,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨21,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨21,by decide⟩ : ProductId)=
    (⟨21,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨22,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨22,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨22,by decide⟩ : ProductId)=
    (⟨22,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2750 : RawRowAt 2750 := by
  change RawRowCertificate (⟨2750,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2750,by decide⟩ : ProductId) (⟨2750,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨21,by decide⟩,⟨22,by decide⟩] [⟨21,by decide⟩,⟨22,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨21,by decide⟩ : ProductId) (⟨21,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨22,by decide⟩ : ProductId) (⟨22,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2750

namespace Row2751

private theorem source_payload : productPayload (⟨2751,by decide⟩ : ProductId)=
    (⟨2751,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2751,by decide⟩ : ParentId)=
    [⟨23,by decide⟩,⟨24,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2751,by decide⟩ : ProductId)=
    [⟨23,by decide⟩,⟨24,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨23,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨23,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨23,by decide⟩ : ProductId)=
    (⟨23,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨24,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨24,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨24,by decide⟩ : ProductId)=
    (⟨24,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2751 : RawRowAt 2751 := by
  change RawRowCertificate (⟨2751,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2751,by decide⟩ : ProductId) (⟨2751,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨23,by decide⟩,⟨24,by decide⟩] [⟨23,by decide⟩,⟨24,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨23,by decide⟩ : ProductId) (⟨23,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨24,by decide⟩ : ProductId) (⟨24,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2751

theorem certified : RowBlock 171 := by
  change ∀ i : Fin 16, RawRowAt (2736+i.val)
  exact Fin.cases (Row2736.row_at_2736)
    (Fin.cases (Row2737.row_at_2737)
    (Fin.cases (Row2738.row_at_2738)
    (Fin.cases (Row2739.row_at_2739)
    (Fin.cases (Row2740.row_at_2740)
    (Fin.cases (Row2741.row_at_2741)
    (Fin.cases (Row2742.row_at_2742)
    (Fin.cases (Row2743.row_at_2743)
    (Fin.cases (Row2744.row_at_2744)
    (Fin.cases (Row2745.row_at_2745)
    (Fin.cases (Row2746.row_at_2746)
    (Fin.cases (Row2747.row_at_2747)
    (Fin.cases (Row2748.row_at_2748)
    (Fin.cases (Row2749.row_at_2749)
    (Fin.cases (Row2750.row_at_2750)
    (Fin.cases (Row2751.row_at_2751)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block171.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block171

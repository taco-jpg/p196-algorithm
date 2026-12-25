import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2752 through 2767. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block172

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2752

private theorem source_payload : productPayload (⟨2752,by decide⟩ : ProductId)=
    (⟨2752,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2752,by decide⟩ : ParentId)=
    [⟨25,by decide⟩,⟨26,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2752,by decide⟩ : ProductId)=
    [⟨25,by decide⟩,⟨26,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨25,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨25,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨25,by decide⟩ : ProductId)=
    (⟨25,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨26,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨26,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨26,by decide⟩ : ProductId)=
    (⟨26,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2752 : RawRowAt 2752 := by
  change RawRowCertificate (⟨2752,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2752,by decide⟩ : ProductId) (⟨2752,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨25,by decide⟩,⟨26,by decide⟩] [⟨25,by decide⟩,⟨26,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨25,by decide⟩ : ProductId) (⟨25,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨26,by decide⟩ : ProductId) (⟨26,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2752

namespace Row2753

private theorem source_payload : productPayload (⟨2753,by decide⟩ : ProductId)=
    (⟨2753,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2753,by decide⟩ : ParentId)=
    [⟨327,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2753,by decide⟩ : ProductId)=
    [⟨327,by decide⟩] := rfl

private def boundary120 : Boundary :=
  ⟨⟨4,by decide⟩,⟨10,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_120 : row (⟨120,by decide⟩ : BaseId)=boundary120 := rfl

private theorem target_last_0 : parentHistory (⟨327,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨120,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨327,by decide⟩ : ParentId)=boundaryObservation boundary120 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_120
private theorem target_payload_0 : productPayload (⟨327,by decide⟩ : ProductId)=
    (⟨327,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary120) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2753 : RawRowAt 2753 := by
  change RawRowCertificate (⟨2753,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2753,by decide⟩ : ProductId) (⟨2753,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨327,by decide⟩] [⟨327,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨327,by decide⟩ : ProductId) (⟨327,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary120) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2753

namespace Row2754

private theorem source_payload : productPayload (⟨2754,by decide⟩ : ProductId)=
    (⟨2754,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2754,by decide⟩ : ParentId)=
    [⟨328,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2754,by decide⟩ : ProductId)=
    [⟨328,by decide⟩] := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨328,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨328,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_122
private theorem target_payload_0 : productPayload (⟨328,by decide⟩ : ProductId)=
    (⟨328,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2754 : RawRowAt 2754 := by
  change RawRowCertificate (⟨2754,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2754,by decide⟩ : ProductId) (⟨2754,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨328,by decide⟩] [⟨328,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨328,by decide⟩ : ProductId) (⟨328,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2754

namespace Row2755

private theorem source_payload : productPayload (⟨2755,by decide⟩ : ProductId)=
    (⟨2755,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2755,by decide⟩ : ParentId)=
    [⟨329,by decide⟩,⟨330,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2755,by decide⟩ : ProductId)=
    [⟨329,by decide⟩,⟨330,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨329,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨329,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨329,by decide⟩ : ProductId)=
    (⟨329,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨330,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨330,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨330,by decide⟩ : ProductId)=
    (⟨330,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2755 : RawRowAt 2755 := by
  change RawRowCertificate (⟨2755,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2755,by decide⟩ : ProductId) (⟨2755,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨329,by decide⟩,⟨330,by decide⟩] [⟨329,by decide⟩,⟨330,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨329,by decide⟩ : ProductId) (⟨329,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨330,by decide⟩ : ProductId) (⟨330,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2755

namespace Row2756

private theorem source_payload : productPayload (⟨2756,by decide⟩ : ProductId)=
    (⟨2756,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2756,by decide⟩ : ParentId)=
    [⟨331,by decide⟩,⟨332,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2756,by decide⟩ : ProductId)=
    [⟨331,by decide⟩,⟨332,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨331,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨331,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨331,by decide⟩ : ProductId)=
    (⟨331,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨332,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨332,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨332,by decide⟩ : ProductId)=
    (⟨332,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2756 : RawRowAt 2756 := by
  change RawRowCertificate (⟨2756,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2756,by decide⟩ : ProductId) (⟨2756,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨331,by decide⟩,⟨332,by decide⟩] [⟨331,by decide⟩,⟨332,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨331,by decide⟩ : ProductId) (⟨331,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨332,by decide⟩ : ProductId) (⟨332,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2756

namespace Row2757

private theorem source_payload : productPayload (⟨2757,by decide⟩ : ProductId)=
    (⟨2757,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2757,by decide⟩ : ParentId)=
    [⟨333,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2757,by decide⟩ : ProductId)=
    [⟨333,by decide⟩] := rfl

private def boundary120 : Boundary :=
  ⟨⟨4,by decide⟩,⟨10,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_120 : row (⟨120,by decide⟩ : BaseId)=boundary120 := rfl

private theorem target_last_0 : parentHistory (⟨333,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨120,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨333,by decide⟩ : ParentId)=boundaryObservation boundary120 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_120
private theorem target_payload_0 : productPayload (⟨333,by decide⟩ : ProductId)=
    (⟨333,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary120) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2757 : RawRowAt 2757 := by
  change RawRowCertificate (⟨2757,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2757,by decide⟩ : ProductId) (⟨2757,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨333,by decide⟩] [⟨333,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨333,by decide⟩ : ProductId) (⟨333,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary120) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2757

namespace Row2758

private theorem source_payload : productPayload (⟨2758,by decide⟩ : ProductId)=
    (⟨2758,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2758,by decide⟩ : ParentId)=
    [⟨334,by decide⟩,⟨335,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2758,by decide⟩ : ProductId)=
    [⟨334,by decide⟩,⟨335,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨334,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨334,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨334,by decide⟩ : ProductId)=
    (⟨334,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨335,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨335,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨335,by decide⟩ : ProductId)=
    (⟨335,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2758 : RawRowAt 2758 := by
  change RawRowCertificate (⟨2758,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2758,by decide⟩ : ProductId) (⟨2758,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨334,by decide⟩,⟨335,by decide⟩] [⟨334,by decide⟩,⟨335,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨334,by decide⟩ : ProductId) (⟨334,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨335,by decide⟩ : ProductId) (⟨335,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2758

namespace Row2759

private theorem source_payload : productPayload (⟨2759,by decide⟩ : ProductId)=
    (⟨2759,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2759,by decide⟩ : ParentId)=
    [⟨336,by decide⟩,⟨337,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2759,by decide⟩ : ProductId)=
    [⟨336,by decide⟩,⟨337,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨336,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨336,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨336,by decide⟩ : ProductId)=
    (⟨336,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨337,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨337,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨337,by decide⟩ : ProductId)=
    (⟨337,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2759 : RawRowAt 2759 := by
  change RawRowCertificate (⟨2759,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2759,by decide⟩ : ProductId) (⟨2759,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨336,by decide⟩,⟨337,by decide⟩] [⟨336,by decide⟩,⟨337,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨336,by decide⟩ : ProductId) (⟨336,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨337,by decide⟩ : ProductId) (⟨337,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2759

namespace Row2760

private theorem source_payload : productPayload (⟨2760,by decide⟩ : ProductId)=
    (⟨2760,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2760,by decide⟩ : ParentId)=
    [⟨338,by decide⟩,⟨339,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2760,by decide⟩ : ProductId)=
    [⟨338,by decide⟩,⟨339,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨338,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨338,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨338,by decide⟩ : ProductId)=
    (⟨338,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨339,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨339,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨339,by decide⟩ : ProductId)=
    (⟨339,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2760 : RawRowAt 2760 := by
  change RawRowCertificate (⟨2760,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2760,by decide⟩ : ProductId) (⟨2760,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨338,by decide⟩,⟨339,by decide⟩] [⟨338,by decide⟩,⟨339,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨338,by decide⟩ : ProductId) (⟨338,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨339,by decide⟩ : ProductId) (⟨339,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2760

namespace Row2761

private theorem source_payload : productPayload (⟨2761,by decide⟩ : ProductId)=
    (⟨2761,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2761,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2761,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2761 : RawRowAt 2761 := by
  change RawRowCertificate (⟨2761,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2761,by decide⟩ : ProductId) (⟨2761,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2761

namespace Row2762

private theorem source_payload : productPayload (⟨2762,by decide⟩ : ProductId)=
    (⟨2762,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2762,by decide⟩ : ParentId)=
    [⟨340,by decide⟩,⟨341,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2762,by decide⟩ : ProductId)=
    [⟨340,by decide⟩,⟨341,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨340,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨340,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨340,by decide⟩ : ProductId)=
    (⟨340,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨341,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨341,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨341,by decide⟩ : ProductId)=
    (⟨341,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2762 : RawRowAt 2762 := by
  change RawRowCertificate (⟨2762,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2762,by decide⟩ : ProductId) (⟨2762,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨340,by decide⟩,⟨341,by decide⟩] [⟨340,by decide⟩,⟨341,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨340,by decide⟩ : ProductId) (⟨340,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨341,by decide⟩ : ProductId) (⟨341,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2762

namespace Row2763

private theorem source_payload : productPayload (⟨2763,by decide⟩ : ProductId)=
    (⟨2763,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2763,by decide⟩ : ParentId)=
    [⟨342,by decide⟩,⟨343,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2763,by decide⟩ : ProductId)=
    [⟨342,by decide⟩,⟨343,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨342,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨342,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨342,by decide⟩ : ProductId)=
    (⟨342,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨343,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨343,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨343,by decide⟩ : ProductId)=
    (⟨343,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2763 : RawRowAt 2763 := by
  change RawRowCertificate (⟨2763,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2763,by decide⟩ : ProductId) (⟨2763,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨342,by decide⟩,⟨343,by decide⟩] [⟨342,by decide⟩,⟨343,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨342,by decide⟩ : ProductId) (⟨342,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨343,by decide⟩ : ProductId) (⟨343,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2763

namespace Row2764

private theorem source_payload : productPayload (⟨2764,by decide⟩ : ProductId)=
    (⟨2764,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2764,by decide⟩ : ParentId)=
    [⟨344,by decide⟩,⟨345,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2764,by decide⟩ : ProductId)=
    [⟨344,by decide⟩,⟨345,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨344,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨344,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨344,by decide⟩ : ProductId)=
    (⟨344,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨345,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨345,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨345,by decide⟩ : ProductId)=
    (⟨345,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2764 : RawRowAt 2764 := by
  change RawRowCertificate (⟨2764,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2764,by decide⟩ : ProductId) (⟨2764,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨344,by decide⟩,⟨345,by decide⟩] [⟨344,by decide⟩,⟨345,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨344,by decide⟩ : ProductId) (⟨344,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨345,by decide⟩ : ProductId) (⟨345,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2764

namespace Row2765

private theorem source_payload : productPayload (⟨2765,by decide⟩ : ProductId)=
    (⟨2765,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2765,by decide⟩ : ParentId)=
    [⟨346,by decide⟩,⟨347,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2765,by decide⟩ : ProductId)=
    [⟨346,by decide⟩,⟨347,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨346,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨346,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨346,by decide⟩ : ProductId)=
    (⟨346,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨347,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨347,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨347,by decide⟩ : ProductId)=
    (⟨347,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2765 : RawRowAt 2765 := by
  change RawRowCertificate (⟨2765,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2765,by decide⟩ : ProductId) (⟨2765,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨346,by decide⟩,⟨347,by decide⟩] [⟨346,by decide⟩,⟨347,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨346,by decide⟩ : ProductId) (⟨346,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨347,by decide⟩ : ProductId) (⟨347,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2765

namespace Row2766

private theorem source_payload : productPayload (⟨2766,by decide⟩ : ProductId)=
    (⟨2766,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2766,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2766,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2766 : RawRowAt 2766 := by
  change RawRowCertificate (⟨2766,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2766,by decide⟩ : ProductId) (⟨2766,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2766

namespace Row2767

private theorem source_payload : productPayload (⟨2767,by decide⟩ : ProductId)=
    (⟨2767,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2767,by decide⟩ : ParentId)=
    [⟨40,by decide⟩,⟨41,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2767,by decide⟩ : ProductId)=
    [⟨40,by decide⟩,⟨41,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨40,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨40,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨40,by decide⟩ : ProductId)=
    (⟨40,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨41,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨41,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨41,by decide⟩ : ProductId)=
    (⟨41,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2767 : RawRowAt 2767 := by
  change RawRowCertificate (⟨2767,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2767,by decide⟩ : ProductId) (⟨2767,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨40,by decide⟩,⟨41,by decide⟩] [⟨40,by decide⟩,⟨41,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨40,by decide⟩ : ProductId) (⟨40,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨41,by decide⟩ : ProductId) (⟨41,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2767

theorem certified : RowBlock 172 := by
  change ∀ i : Fin 16, RawRowAt (2752+i.val)
  exact Fin.cases (Row2752.row_at_2752)
    (Fin.cases (Row2753.row_at_2753)
    (Fin.cases (Row2754.row_at_2754)
    (Fin.cases (Row2755.row_at_2755)
    (Fin.cases (Row2756.row_at_2756)
    (Fin.cases (Row2757.row_at_2757)
    (Fin.cases (Row2758.row_at_2758)
    (Fin.cases (Row2759.row_at_2759)
    (Fin.cases (Row2760.row_at_2760)
    (Fin.cases (Row2761.row_at_2761)
    (Fin.cases (Row2762.row_at_2762)
    (Fin.cases (Row2763.row_at_2763)
    (Fin.cases (Row2764.row_at_2764)
    (Fin.cases (Row2765.row_at_2765)
    (Fin.cases (Row2766.row_at_2766)
    (Fin.cases (Row2767.row_at_2767)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block172.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block172

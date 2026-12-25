import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2656 through 2671. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block166

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2656

private theorem source_payload : productPayload (⟨2656,by decide⟩ : ProductId)=
    (⟨2656,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2656,by decide⟩ : ParentId)=
    [⟨518,by decide⟩,⟨519,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2656,by decide⟩ : ProductId)=
    [⟨518,by decide⟩,⟨519,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨518,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨518,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨518,by decide⟩ : ProductId)=
    (⟨518,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨519,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨519,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨519,by decide⟩ : ProductId)=
    (⟨519,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2656 : RawRowAt 2656 := by
  change RawRowCertificate (⟨2656,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2656,by decide⟩ : ProductId) (⟨2656,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨518,by decide⟩,⟨519,by decide⟩] [⟨518,by decide⟩,⟨519,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨518,by decide⟩ : ProductId) (⟨518,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨519,by decide⟩ : ProductId) (⟨519,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2656

namespace Row2657

private theorem source_payload : productPayload (⟨2657,by decide⟩ : ProductId)=
    (⟨2657,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2657,by decide⟩ : ParentId)=
    [⟨640,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2657,by decide⟩ : ProductId)=
    [⟨640,by decide⟩] := rfl

private def boundary120 : Boundary :=
  ⟨⟨4,by decide⟩,⟨10,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_120 : row (⟨120,by decide⟩ : BaseId)=boundary120 := rfl

private theorem target_last_0 : parentHistory (⟨640,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨120,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨640,by decide⟩ : ParentId)=boundaryObservation boundary120 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_120
private theorem target_payload_0 : productPayload (⟨640,by decide⟩ : ProductId)=
    (⟨640,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary120) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary120)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2657 : RawRowAt 2657 := by
  change RawRowCertificate (⟨2657,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2657,by decide⟩ : ProductId) (⟨2657,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨640,by decide⟩] [⟨640,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨640,by decide⟩ : ProductId) (⟨640,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary120) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2657

namespace Row2658

private theorem source_payload : productPayload (⟨2658,by decide⟩ : ProductId)=
    (⟨2658,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2658,by decide⟩ : ParentId)=
    [⟨641,by decide⟩,⟨642,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2658,by decide⟩ : ProductId)=
    [⟨641,by decide⟩,⟨642,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨641,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨641,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨641,by decide⟩ : ProductId)=
    (⟨641,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨642,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨642,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨642,by decide⟩ : ProductId)=
    (⟨642,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2658 : RawRowAt 2658 := by
  change RawRowCertificate (⟨2658,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2658,by decide⟩ : ProductId) (⟨2658,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨641,by decide⟩,⟨642,by decide⟩] [⟨641,by decide⟩,⟨642,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨641,by decide⟩ : ProductId) (⟨641,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨642,by decide⟩ : ProductId) (⟨642,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2658

namespace Row2659

private theorem source_payload : productPayload (⟨2659,by decide⟩ : ProductId)=
    (⟨2659,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2659,by decide⟩ : ParentId)=
    [⟨643,by decide⟩,⟨644,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2659,by decide⟩ : ProductId)=
    [⟨643,by decide⟩,⟨644,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨643,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨643,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨643,by decide⟩ : ProductId)=
    (⟨643,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨644,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨644,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨644,by decide⟩ : ProductId)=
    (⟨644,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2659 : RawRowAt 2659 := by
  change RawRowCertificate (⟨2659,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2659,by decide⟩ : ProductId) (⟨2659,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨643,by decide⟩,⟨644,by decide⟩] [⟨643,by decide⟩,⟨644,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨643,by decide⟩ : ProductId) (⟨643,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨644,by decide⟩ : ProductId) (⟨644,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2659

namespace Row2660

private theorem source_payload : productPayload (⟨2660,by decide⟩ : ProductId)=
    (⟨2660,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2660,by decide⟩ : ParentId)=
    [⟨645,by decide⟩,⟨646,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2660,by decide⟩ : ProductId)=
    [⟨645,by decide⟩,⟨646,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨645,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨645,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨645,by decide⟩ : ProductId)=
    (⟨645,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨646,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨646,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨646,by decide⟩ : ProductId)=
    (⟨646,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2660 : RawRowAt 2660 := by
  change RawRowCertificate (⟨2660,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2660,by decide⟩ : ProductId) (⟨2660,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨645,by decide⟩,⟨646,by decide⟩] [⟨645,by decide⟩,⟨646,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨645,by decide⟩ : ProductId) (⟨645,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨646,by decide⟩ : ProductId) (⟨646,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2660

namespace Row2661

private theorem source_payload : productPayload (⟨2661,by decide⟩ : ProductId)=
    (⟨2661,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2661,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2661,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2661 : RawRowAt 2661 := by
  change RawRowCertificate (⟨2661,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2661,by decide⟩ : ProductId) (⟨2661,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2661

namespace Row2662

private theorem source_payload : productPayload (⟨2662,by decide⟩ : ProductId)=
    (⟨2662,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2662,by decide⟩ : ParentId)=
    [⟨647,by decide⟩,⟨648,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2662,by decide⟩ : ProductId)=
    [⟨647,by decide⟩,⟨648,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨647,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨647,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨647,by decide⟩ : ProductId)=
    (⟨647,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨648,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨648,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨648,by decide⟩ : ProductId)=
    (⟨648,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2662 : RawRowAt 2662 := by
  change RawRowCertificate (⟨2662,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2662,by decide⟩ : ProductId) (⟨2662,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨647,by decide⟩,⟨648,by decide⟩] [⟨647,by decide⟩,⟨648,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨647,by decide⟩ : ProductId) (⟨647,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨648,by decide⟩ : ProductId) (⟨648,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2662

namespace Row2663

private theorem source_payload : productPayload (⟨2663,by decide⟩ : ProductId)=
    (⟨2663,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2663,by decide⟩ : ParentId)=
    [⟨649,by decide⟩,⟨650,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2663,by decide⟩ : ProductId)=
    [⟨649,by decide⟩,⟨650,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨649,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨649,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨649,by decide⟩ : ProductId)=
    (⟨649,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨650,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨650,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨650,by decide⟩ : ProductId)=
    (⟨650,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2663 : RawRowAt 2663 := by
  change RawRowCertificate (⟨2663,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2663,by decide⟩ : ProductId) (⟨2663,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨649,by decide⟩,⟨650,by decide⟩] [⟨649,by decide⟩,⟨650,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨649,by decide⟩ : ProductId) (⟨649,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨650,by decide⟩ : ProductId) (⟨650,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2663

namespace Row2664

private theorem source_payload : productPayload (⟨2664,by decide⟩ : ProductId)=
    (⟨2664,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2664,by decide⟩ : ParentId)=
    [⟨651,by decide⟩,⟨652,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2664,by decide⟩ : ProductId)=
    [⟨651,by decide⟩,⟨652,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨651,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨651,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨651,by decide⟩ : ProductId)=
    (⟨651,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨652,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨652,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨652,by decide⟩ : ProductId)=
    (⟨652,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2664 : RawRowAt 2664 := by
  change RawRowCertificate (⟨2664,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2664,by decide⟩ : ProductId) (⟨2664,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨651,by decide⟩,⟨652,by decide⟩] [⟨651,by decide⟩,⟨652,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨651,by decide⟩ : ProductId) (⟨651,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨652,by decide⟩ : ProductId) (⟨652,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2664

namespace Row2665

private theorem source_payload : productPayload (⟨2665,by decide⟩ : ProductId)=
    (⟨2665,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2665,by decide⟩ : ParentId)=
    [⟨653,by decide⟩,⟨654,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2665,by decide⟩ : ProductId)=
    [⟨653,by decide⟩,⟨654,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨653,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨653,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨653,by decide⟩ : ProductId)=
    (⟨653,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨654,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨654,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨654,by decide⟩ : ProductId)=
    (⟨654,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2665 : RawRowAt 2665 := by
  change RawRowCertificate (⟨2665,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2665,by decide⟩ : ProductId) (⟨2665,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨653,by decide⟩,⟨654,by decide⟩] [⟨653,by decide⟩,⟨654,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨653,by decide⟩ : ProductId) (⟨653,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨654,by decide⟩ : ProductId) (⟨654,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2665

namespace Row2666

private theorem source_payload : productPayload (⟨2666,by decide⟩ : ProductId)=
    (⟨2666,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2666,by decide⟩ : ParentId)=
    [⟨655,by decide⟩,⟨656,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2666,by decide⟩ : ProductId)=
    [⟨655,by decide⟩,⟨656,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨655,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨655,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨655,by decide⟩ : ProductId)=
    (⟨655,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨656,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨656,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨656,by decide⟩ : ProductId)=
    (⟨656,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2666 : RawRowAt 2666 := by
  change RawRowCertificate (⟨2666,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2666,by decide⟩ : ProductId) (⟨2666,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨655,by decide⟩,⟨656,by decide⟩] [⟨655,by decide⟩,⟨656,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨655,by decide⟩ : ProductId) (⟨655,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨656,by decide⟩ : ProductId) (⟨656,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2666

namespace Row2667

private theorem source_payload : productPayload (⟨2667,by decide⟩ : ProductId)=
    (⟨2667,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2667,by decide⟩ : ParentId)=
    [⟨657,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2667,by decide⟩ : ProductId)=
    [⟨657,by decide⟩] := rfl

private def boundary120 : Boundary :=
  ⟨⟨4,by decide⟩,⟨10,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_120 : row (⟨120,by decide⟩ : BaseId)=boundary120 := rfl

private theorem target_last_0 : parentHistory (⟨657,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨120,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨657,by decide⟩ : ParentId)=boundaryObservation boundary120 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_120
private theorem target_payload_0 : productPayload (⟨657,by decide⟩ : ProductId)=
    (⟨657,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary120) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary120)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2667 : RawRowAt 2667 := by
  change RawRowCertificate (⟨2667,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2667,by decide⟩ : ProductId) (⟨2667,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨657,by decide⟩] [⟨657,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨657,by decide⟩ : ProductId) (⟨657,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary120) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2667

namespace Row2668

private theorem source_payload : productPayload (⟨2668,by decide⟩ : ProductId)=
    (⟨2668,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2668,by decide⟩ : ParentId)=
    [⟨658,by decide⟩,⟨659,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2668,by decide⟩ : ProductId)=
    [⟨658,by decide⟩,⟨659,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨658,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨658,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨658,by decide⟩ : ProductId)=
    (⟨658,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨659,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨659,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨659,by decide⟩ : ProductId)=
    (⟨659,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2668 : RawRowAt 2668 := by
  change RawRowCertificate (⟨2668,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2668,by decide⟩ : ProductId) (⟨2668,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨658,by decide⟩,⟨659,by decide⟩] [⟨658,by decide⟩,⟨659,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨658,by decide⟩ : ProductId) (⟨658,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨659,by decide⟩ : ProductId) (⟨659,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2668

namespace Row2669

private theorem source_payload : productPayload (⟨2669,by decide⟩ : ProductId)=
    (⟨2669,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2669,by decide⟩ : ParentId)=
    [⟨660,by decide⟩,⟨661,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2669,by decide⟩ : ProductId)=
    [⟨660,by decide⟩,⟨661,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨660,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨660,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨660,by decide⟩ : ProductId)=
    (⟨660,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨661,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨661,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨661,by decide⟩ : ProductId)=
    (⟨661,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2669 : RawRowAt 2669 := by
  change RawRowCertificate (⟨2669,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2669,by decide⟩ : ProductId) (⟨2669,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨660,by decide⟩,⟨661,by decide⟩] [⟨660,by decide⟩,⟨661,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨660,by decide⟩ : ProductId) (⟨660,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨661,by decide⟩ : ProductId) (⟨661,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2669

namespace Row2670

private theorem source_payload : productPayload (⟨2670,by decide⟩ : ProductId)=
    (⟨2670,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2670,by decide⟩ : ParentId)=
    [⟨662,by decide⟩,⟨663,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2670,by decide⟩ : ProductId)=
    [⟨662,by decide⟩,⟨663,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨662,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨662,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨662,by decide⟩ : ProductId)=
    (⟨662,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨663,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨663,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨663,by decide⟩ : ProductId)=
    (⟨663,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2670 : RawRowAt 2670 := by
  change RawRowCertificate (⟨2670,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2670,by decide⟩ : ProductId) (⟨2670,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨662,by decide⟩,⟨663,by decide⟩] [⟨662,by decide⟩,⟨663,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨662,by decide⟩ : ProductId) (⟨662,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨663,by decide⟩ : ProductId) (⟨663,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2670

namespace Row2671

private theorem source_payload : productPayload (⟨2671,by decide⟩ : ProductId)=
    (⟨2671,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2671,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2671,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2671 : RawRowAt 2671 := by
  change RawRowCertificate (⟨2671,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2671,by decide⟩ : ProductId) (⟨2671,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2671

theorem certified : RowBlock 166 := by
  change ∀ i : Fin 16, RawRowAt (2656+i.val)
  exact Fin.cases (Row2656.row_at_2656)
    (Fin.cases (Row2657.row_at_2657)
    (Fin.cases (Row2658.row_at_2658)
    (Fin.cases (Row2659.row_at_2659)
    (Fin.cases (Row2660.row_at_2660)
    (Fin.cases (Row2661.row_at_2661)
    (Fin.cases (Row2662.row_at_2662)
    (Fin.cases (Row2663.row_at_2663)
    (Fin.cases (Row2664.row_at_2664)
    (Fin.cases (Row2665.row_at_2665)
    (Fin.cases (Row2666.row_at_2666)
    (Fin.cases (Row2667.row_at_2667)
    (Fin.cases (Row2668.row_at_2668)
    (Fin.cases (Row2669.row_at_2669)
    (Fin.cases (Row2670.row_at_2670)
    (Fin.cases (Row2671.row_at_2671)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block166.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block166

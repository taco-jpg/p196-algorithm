import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2768 through 2783. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block173

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2768

private theorem source_payload : productPayload (⟨2768,by decide⟩ : ProductId)=
    (⟨2768,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2768,by decide⟩ : ParentId)=
    [⟨42,by decide⟩,⟨43,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2768,by decide⟩ : ProductId)=
    [⟨42,by decide⟩,⟨43,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨42,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨42,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨42,by decide⟩ : ProductId)=
    (⟨42,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨43,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨43,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨43,by decide⟩ : ProductId)=
    (⟨43,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2768 : RawRowAt 2768 := by
  change RawRowCertificate (⟨2768,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2768,by decide⟩ : ProductId) (⟨2768,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨42,by decide⟩,⟨43,by decide⟩] [⟨42,by decide⟩,⟨43,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨42,by decide⟩ : ProductId) (⟨42,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨43,by decide⟩ : ProductId) (⟨43,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2768

namespace Row2769

private theorem source_payload : productPayload (⟨2769,by decide⟩ : ProductId)=
    (⟨2769,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2769,by decide⟩ : ParentId)=
    [⟨44,by decide⟩,⟨45,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2769,by decide⟩ : ProductId)=
    [⟨44,by decide⟩,⟨45,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨44,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨44,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨44,by decide⟩ : ProductId)=
    (⟨44,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨45,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨45,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨45,by decide⟩ : ProductId)=
    (⟨45,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2769 : RawRowAt 2769 := by
  change RawRowCertificate (⟨2769,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2769,by decide⟩ : ProductId) (⟨2769,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨44,by decide⟩,⟨45,by decide⟩] [⟨44,by decide⟩,⟨45,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨44,by decide⟩ : ProductId) (⟨44,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨45,by decide⟩ : ProductId) (⟨45,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2769

namespace Row2770

private theorem source_payload : productPayload (⟨2770,by decide⟩ : ProductId)=
    (⟨2770,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2770,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2770,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2770 : RawRowAt 2770 := by
  change RawRowCertificate (⟨2770,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2770,by decide⟩ : ProductId) (⟨2770,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2770

namespace Row2771

private theorem source_payload : productPayload (⟨2771,by decide⟩ : ProductId)=
    (⟨2771,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2771,by decide⟩ : ParentId)=
    [⟨46,by decide⟩,⟨47,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2771,by decide⟩ : ProductId)=
    [⟨46,by decide⟩,⟨47,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨46,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨46,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨46,by decide⟩ : ProductId)=
    (⟨46,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨47,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨47,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨47,by decide⟩ : ProductId)=
    (⟨47,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2771 : RawRowAt 2771 := by
  change RawRowCertificate (⟨2771,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2771,by decide⟩ : ProductId) (⟨2771,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨46,by decide⟩,⟨47,by decide⟩] [⟨46,by decide⟩,⟨47,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨46,by decide⟩ : ProductId) (⟨46,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨47,by decide⟩ : ProductId) (⟨47,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2771

namespace Row2772

private theorem source_payload : productPayload (⟨2772,by decide⟩ : ProductId)=
    (⟨2772,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2772,by decide⟩ : ParentId)=
    [⟨48,by decide⟩,⟨49,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2772,by decide⟩ : ProductId)=
    [⟨48,by decide⟩,⟨49,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨48,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨48,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨48,by decide⟩ : ProductId)=
    (⟨48,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨49,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨49,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨49,by decide⟩ : ProductId)=
    (⟨49,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2772 : RawRowAt 2772 := by
  change RawRowCertificate (⟨2772,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2772,by decide⟩ : ProductId) (⟨2772,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨48,by decide⟩,⟨49,by decide⟩] [⟨48,by decide⟩,⟨49,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨48,by decide⟩ : ProductId) (⟨48,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨49,by decide⟩ : ProductId) (⟨49,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2772

namespace Row2773

private theorem source_payload : productPayload (⟨2773,by decide⟩ : ProductId)=
    (⟨2773,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2773,by decide⟩ : ParentId)=
    [⟨50,by decide⟩,⟨51,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2773,by decide⟩ : ProductId)=
    [⟨50,by decide⟩,⟨51,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨50,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨50,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨50,by decide⟩ : ProductId)=
    (⟨50,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨51,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨51,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨51,by decide⟩ : ProductId)=
    (⟨51,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2773 : RawRowAt 2773 := by
  change RawRowCertificate (⟨2773,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2773,by decide⟩ : ProductId) (⟨2773,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨50,by decide⟩,⟨51,by decide⟩] [⟨50,by decide⟩,⟨51,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨50,by decide⟩ : ProductId) (⟨50,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨51,by decide⟩ : ProductId) (⟨51,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2773

namespace Row2774

private theorem source_payload : productPayload (⟨2774,by decide⟩ : ProductId)=
    (⟨2774,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2774,by decide⟩ : ParentId)=
    [⟨52,by decide⟩,⟨53,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2774,by decide⟩ : ProductId)=
    [⟨52,by decide⟩,⟨53,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨52,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨52,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨52,by decide⟩ : ProductId)=
    (⟨52,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨53,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨53,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨53,by decide⟩ : ProductId)=
    (⟨53,by decide⟩,⟨588,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨392,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2774 : RawRowAt 2774 := by
  change RawRowCertificate (⟨2774,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2774,by decide⟩ : ProductId) (⟨2774,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨52,by decide⟩,⟨53,by decide⟩] [⟨52,by decide⟩,⟨53,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨52,by decide⟩ : ProductId) (⟨52,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨53,by decide⟩ : ProductId) (⟨53,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2774

namespace Row2775

private theorem source_payload : productPayload (⟨2775,by decide⟩ : ProductId)=
    (⟨2775,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2775,by decide⟩ : ParentId)=
    [⟨54,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2775,by decide⟩ : ProductId)=
    [⟨54,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨54,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨54,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨54,by decide⟩ : ProductId)=
    (⟨54,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2775 : RawRowAt 2775 := by
  change RawRowCertificate (⟨2775,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2775,by decide⟩ : ProductId) (⟨2775,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨54,by decide⟩] [⟨54,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨54,by decide⟩ : ProductId) (⟨54,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2775

namespace Row2776

private theorem source_payload : productPayload (⟨2776,by decide⟩ : ProductId)=
    (⟨2776,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2776,by decide⟩ : ParentId)=
    [⟨55,by decide⟩,⟨56,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2776,by decide⟩ : ProductId)=
    [⟨55,by decide⟩,⟨56,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨55,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨55,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨55,by decide⟩ : ProductId)=
    (⟨55,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨56,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨56,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨56,by decide⟩ : ProductId)=
    (⟨56,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2776 : RawRowAt 2776 := by
  change RawRowCertificate (⟨2776,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2776,by decide⟩ : ProductId) (⟨2776,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨55,by decide⟩,⟨56,by decide⟩] [⟨55,by decide⟩,⟨56,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨55,by decide⟩ : ProductId) (⟨55,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨56,by decide⟩ : ProductId) (⟨56,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2776

namespace Row2777

private theorem source_payload : productPayload (⟨2777,by decide⟩ : ProductId)=
    (⟨2777,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2777,by decide⟩ : ParentId)=
    [⟨57,by decide⟩,⟨58,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2777,by decide⟩ : ProductId)=
    [⟨57,by decide⟩,⟨58,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨57,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨57,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨57,by decide⟩ : ProductId)=
    (⟨57,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨58,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨58,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨58,by decide⟩ : ProductId)=
    (⟨58,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2777 : RawRowAt 2777 := by
  change RawRowCertificate (⟨2777,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2777,by decide⟩ : ProductId) (⟨2777,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨57,by decide⟩,⟨58,by decide⟩] [⟨57,by decide⟩,⟨58,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨57,by decide⟩ : ProductId) (⟨57,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨58,by decide⟩ : ProductId) (⟨58,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2777

namespace Row2778

private theorem source_payload : productPayload (⟨2778,by decide⟩ : ProductId)=
    (⟨2778,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2778,by decide⟩ : ParentId)=
    [⟨59,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2778,by decide⟩ : ProductId)=
    [⟨59,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨59,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨59,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨59,by decide⟩ : ProductId)=
    (⟨59,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2778 : RawRowAt 2778 := by
  change RawRowCertificate (⟨2778,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2778,by decide⟩ : ProductId) (⟨2778,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨59,by decide⟩] [⟨59,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨59,by decide⟩ : ProductId) (⟨59,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2778

namespace Row2779

private theorem source_payload : productPayload (⟨2779,by decide⟩ : ProductId)=
    (⟨2779,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2779,by decide⟩ : ParentId)=
    [⟨60,by decide⟩,⟨61,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2779,by decide⟩ : ProductId)=
    [⟨60,by decide⟩,⟨61,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨60,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨60,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨60,by decide⟩ : ProductId)=
    (⟨60,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨61,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨61,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨61,by decide⟩ : ProductId)=
    (⟨61,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2779 : RawRowAt 2779 := by
  change RawRowCertificate (⟨2779,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2779,by decide⟩ : ProductId) (⟨2779,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨60,by decide⟩,⟨61,by decide⟩] [⟨60,by decide⟩,⟨61,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨60,by decide⟩ : ProductId) (⟨60,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨61,by decide⟩ : ProductId) (⟨61,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2779

namespace Row2780

private theorem source_payload : productPayload (⟨2780,by decide⟩ : ProductId)=
    (⟨2780,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2780,by decide⟩ : ParentId)=
    [⟨62,by decide⟩,⟨63,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2780,by decide⟩ : ProductId)=
    [⟨62,by decide⟩,⟨63,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨62,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨62,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨62,by decide⟩ : ProductId)=
    (⟨62,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨63,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨63,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨63,by decide⟩ : ProductId)=
    (⟨63,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2780 : RawRowAt 2780 := by
  change RawRowCertificate (⟨2780,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2780,by decide⟩ : ProductId) (⟨2780,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨62,by decide⟩,⟨63,by decide⟩] [⟨62,by decide⟩,⟨63,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨62,by decide⟩ : ProductId) (⟨62,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨63,by decide⟩ : ProductId) (⟨63,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2780

namespace Row2781

private theorem source_payload : productPayload (⟨2781,by decide⟩ : ProductId)=
    (⟨2781,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2781,by decide⟩ : ParentId)=
    [⟨64,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2781,by decide⟩ : ProductId)=
    [⟨64,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨64,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨64,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨64,by decide⟩ : ProductId)=
    (⟨64,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2781 : RawRowAt 2781 := by
  change RawRowCertificate (⟨2781,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2781,by decide⟩ : ProductId) (⟨2781,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨64,by decide⟩] [⟨64,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨64,by decide⟩ : ProductId) (⟨64,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2781

namespace Row2782

private theorem source_payload : productPayload (⟨2782,by decide⟩ : ProductId)=
    (⟨2782,by decide⟩,⟨2,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2782,by decide⟩ : ParentId)=
    [⟨65,by decide⟩,⟨66,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2782,by decide⟩ : ProductId)=
    [⟨65,by decide⟩,⟨66,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨65,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨65,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨65,by decide⟩ : ProductId)=
    (⟨65,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨66,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨66,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨66,by decide⟩ : ProductId)=
    (⟨66,by decide⟩,⟨3,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨3,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2782 : RawRowAt 2782 := by
  change RawRowCertificate (⟨2782,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2782,by decide⟩ : ProductId) (⟨2782,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState)
    [⟨65,by decide⟩,⟨66,by decide⟩] [⟨65,by decide⟩,⟨66,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨65,by decide⟩ : ProductId) (⟨65,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨66,by decide⟩ : ProductId) (⟨66,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState) (⟨3,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2782

namespace Row2783

private theorem source_payload : productPayload (⟨2783,by decide⟩ : ProductId)=
    (⟨2783,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2783,by decide⟩ : ParentId)=
    [⟨67,by decide⟩,⟨68,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2783,by decide⟩ : ProductId)=
    [⟨67,by decide⟩,⟨68,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨67,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨67,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨67,by decide⟩ : ProductId)=
    (⟨67,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨68,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨68,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨68,by decide⟩ : ProductId)=
    (⟨68,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2783 : RawRowAt 2783 := by
  change RawRowCertificate (⟨2783,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2783,by decide⟩ : ProductId) (⟨2783,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨67,by decide⟩,⟨68,by decide⟩] [⟨67,by decide⟩,⟨68,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨67,by decide⟩ : ProductId) (⟨67,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨68,by decide⟩ : ProductId) (⟨68,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2783

theorem certified : RowBlock 173 := by
  change ∀ i : Fin 16, RawRowAt (2768+i.val)
  exact Fin.cases (Row2768.row_at_2768)
    (Fin.cases (Row2769.row_at_2769)
    (Fin.cases (Row2770.row_at_2770)
    (Fin.cases (Row2771.row_at_2771)
    (Fin.cases (Row2772.row_at_2772)
    (Fin.cases (Row2773.row_at_2773)
    (Fin.cases (Row2774.row_at_2774)
    (Fin.cases (Row2775.row_at_2775)
    (Fin.cases (Row2776.row_at_2776)
    (Fin.cases (Row2777.row_at_2777)
    (Fin.cases (Row2778.row_at_2778)
    (Fin.cases (Row2779.row_at_2779)
    (Fin.cases (Row2780.row_at_2780)
    (Fin.cases (Row2781.row_at_2781)
    (Fin.cases (Row2782.row_at_2782)
    (Fin.cases (Row2783.row_at_2783)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block173.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block173

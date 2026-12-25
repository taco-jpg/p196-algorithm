import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2688 through 2703. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block168

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2688

private theorem source_payload : productPayload (⟨2688,by decide⟩ : ProductId)=
    (⟨2688,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2688,by decide⟩ : ParentId)=
    [⟨624,by decide⟩,⟨625,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2688,by decide⟩ : ProductId)=
    [⟨624,by decide⟩,⟨625,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨624,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨624,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨624,by decide⟩ : ProductId)=
    (⟨624,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨625,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨625,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨625,by decide⟩ : ProductId)=
    (⟨625,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2688 : RawRowAt 2688 := by
  change RawRowCertificate (⟨2688,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2688,by decide⟩ : ProductId) (⟨2688,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨624,by decide⟩,⟨625,by decide⟩] [⟨624,by decide⟩,⟨625,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨624,by decide⟩ : ProductId) (⟨624,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨625,by decide⟩ : ProductId) (⟨625,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2688

namespace Row2689

private theorem source_payload : productPayload (⟨2689,by decide⟩ : ProductId)=
    (⟨2689,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2689,by decide⟩ : ParentId)=
    [⟨626,by decide⟩,⟨627,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2689,by decide⟩ : ProductId)=
    [⟨626,by decide⟩,⟨627,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨626,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨626,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨626,by decide⟩ : ProductId)=
    (⟨626,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨627,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨627,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨627,by decide⟩ : ProductId)=
    (⟨627,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2689 : RawRowAt 2689 := by
  change RawRowCertificate (⟨2689,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2689,by decide⟩ : ProductId) (⟨2689,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨626,by decide⟩,⟨627,by decide⟩] [⟨626,by decide⟩,⟨627,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨626,by decide⟩ : ProductId) (⟨626,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨627,by decide⟩ : ProductId) (⟨627,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2689

namespace Row2690

private theorem source_payload : productPayload (⟨2690,by decide⟩ : ProductId)=
    (⟨2690,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2690,by decide⟩ : ParentId)=
    [⟨628,by decide⟩,⟨629,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2690,by decide⟩ : ProductId)=
    [⟨628,by decide⟩,⟨629,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨628,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨628,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨628,by decide⟩ : ProductId)=
    (⟨628,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨629,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨629,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨629,by decide⟩ : ProductId)=
    (⟨629,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2690 : RawRowAt 2690 := by
  change RawRowCertificate (⟨2690,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2690,by decide⟩ : ProductId) (⟨2690,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨628,by decide⟩,⟨629,by decide⟩] [⟨628,by decide⟩,⟨629,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨628,by decide⟩ : ProductId) (⟨628,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨629,by decide⟩ : ProductId) (⟨629,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2690

namespace Row2691

private theorem source_payload : productPayload (⟨2691,by decide⟩ : ProductId)=
    (⟨2691,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2691,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2691,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2691 : RawRowAt 2691 := by
  change RawRowCertificate (⟨2691,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2691,by decide⟩ : ProductId) (⟨2691,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2691

namespace Row2692

private theorem source_payload : productPayload (⟨2692,by decide⟩ : ProductId)=
    (⟨2692,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2692,by decide⟩ : ParentId)=
    [⟨630,by decide⟩,⟨631,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2692,by decide⟩ : ProductId)=
    [⟨630,by decide⟩,⟨631,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨630,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨630,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨630,by decide⟩ : ProductId)=
    (⟨630,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨631,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨631,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨631,by decide⟩ : ProductId)=
    (⟨631,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2692 : RawRowAt 2692 := by
  change RawRowCertificate (⟨2692,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2692,by decide⟩ : ProductId) (⟨2692,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨630,by decide⟩,⟨631,by decide⟩] [⟨630,by decide⟩,⟨631,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨630,by decide⟩ : ProductId) (⟨630,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨631,by decide⟩ : ProductId) (⟨631,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2692

namespace Row2693

private theorem source_payload : productPayload (⟨2693,by decide⟩ : ProductId)=
    (⟨2693,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2693,by decide⟩ : ParentId)=
    [⟨632,by decide⟩,⟨633,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2693,by decide⟩ : ProductId)=
    [⟨632,by decide⟩,⟨633,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨632,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨632,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨632,by decide⟩ : ProductId)=
    (⟨632,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨633,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨633,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨633,by decide⟩ : ProductId)=
    (⟨633,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2693 : RawRowAt 2693 := by
  change RawRowCertificate (⟨2693,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2693,by decide⟩ : ProductId) (⟨2693,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨632,by decide⟩,⟨633,by decide⟩] [⟨632,by decide⟩,⟨633,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨632,by decide⟩ : ProductId) (⟨632,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨633,by decide⟩ : ProductId) (⟨633,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2693

namespace Row2694

private theorem source_payload : productPayload (⟨2694,by decide⟩ : ProductId)=
    (⟨2694,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2694,by decide⟩ : ParentId)=
    [⟨634,by decide⟩,⟨635,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2694,by decide⟩ : ProductId)=
    [⟨634,by decide⟩,⟨635,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨634,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨634,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨634,by decide⟩ : ProductId)=
    (⟨634,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨635,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨635,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨635,by decide⟩ : ProductId)=
    (⟨635,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2694 : RawRowAt 2694 := by
  change RawRowCertificate (⟨2694,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2694,by decide⟩ : ProductId) (⟨2694,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨634,by decide⟩,⟨635,by decide⟩] [⟨634,by decide⟩,⟨635,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨634,by decide⟩ : ProductId) (⟨634,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨635,by decide⟩ : ProductId) (⟨635,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2694

namespace Row2695

private theorem source_payload : productPayload (⟨2695,by decide⟩ : ProductId)=
    (⟨2695,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2695,by decide⟩ : ParentId)=
    [⟨636,by decide⟩,⟨637,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2695,by decide⟩ : ProductId)=
    [⟨636,by decide⟩,⟨637,by decide⟩] := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem target_last_0 : parentHistory (⟨636,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨127,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨636,by decide⟩ : ParentId)=boundaryObservation boundary127 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_127
private theorem target_payload_0 : productPayload (⟨636,by decide⟩ : ProductId)=
    (⟨636,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary127)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨637,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨128,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨637,by decide⟩ : ParentId)=boundaryObservation boundary128 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_128
private theorem target_payload_1 : productPayload (⟨637,by decide⟩ : ProductId)=
    (⟨637,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary128)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2695 : RawRowAt 2695 := by
  change RawRowCertificate (⟨2695,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2695,by decide⟩ : ProductId) (⟨2695,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨636,by decide⟩,⟨637,by decide⟩] [⟨636,by decide⟩,⟨637,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨636,by decide⟩ : ProductId) (⟨636,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary127) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨637,by decide⟩ : ProductId) (⟨637,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary128) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2695

namespace Row2696

private theorem source_payload : productPayload (⟨2696,by decide⟩ : ProductId)=
    (⟨2696,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2696,by decide⟩ : ParentId)=
    [⟨638,by decide⟩,⟨639,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2696,by decide⟩ : ProductId)=
    [⟨638,by decide⟩,⟨639,by decide⟩] := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem target_last_0 : parentHistory (⟨638,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨133,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨638,by decide⟩ : ParentId)=boundaryObservation boundary133 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_133
private theorem target_payload_0 : productPayload (⟨638,by decide⟩ : ProductId)=
    (⟨638,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary133)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨639,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨134,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨639,by decide⟩ : ParentId)=boundaryObservation boundary134 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_134
private theorem target_payload_1 : productPayload (⟨639,by decide⟩ : ProductId)=
    (⟨639,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary134)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2696 : RawRowAt 2696 := by
  change RawRowCertificate (⟨2696,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2696,by decide⟩ : ProductId) (⟨2696,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨638,by decide⟩,⟨639,by decide⟩] [⟨638,by decide⟩,⟨639,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨638,by decide⟩ : ProductId) (⟨638,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨639,by decide⟩ : ProductId) (⟨639,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2696

namespace Row2697

private theorem source_payload : productPayload (⟨2697,by decide⟩ : ProductId)=
    (⟨2697,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2697,by decide⟩ : ParentId)=
    [⟨700,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2697,by decide⟩ : ProductId)=
    [⟨700,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨700,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨700,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨700,by decide⟩ : ProductId)=
    (⟨700,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2697 : RawRowAt 2697 := by
  change RawRowCertificate (⟨2697,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2697,by decide⟩ : ProductId) (⟨2697,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨700,by decide⟩] [⟨700,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨700,by decide⟩ : ProductId) (⟨700,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2697

namespace Row2698

private theorem source_payload : productPayload (⟨2698,by decide⟩ : ProductId)=
    (⟨2698,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2698,by decide⟩ : ParentId)=
    [⟨701,by decide⟩,⟨702,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2698,by decide⟩ : ProductId)=
    [⟨701,by decide⟩,⟨702,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨701,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨701,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨701,by decide⟩ : ProductId)=
    (⟨701,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨702,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨702,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨702,by decide⟩ : ProductId)=
    (⟨702,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2698 : RawRowAt 2698 := by
  change RawRowCertificate (⟨2698,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2698,by decide⟩ : ProductId) (⟨2698,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨701,by decide⟩,⟨702,by decide⟩] [⟨701,by decide⟩,⟨702,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨701,by decide⟩ : ProductId) (⟨701,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨702,by decide⟩ : ProductId) (⟨702,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2698

namespace Row2699

private theorem source_payload : productPayload (⟨2699,by decide⟩ : ProductId)=
    (⟨2699,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2699,by decide⟩ : ParentId)=
    [⟨703,by decide⟩,⟨704,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2699,by decide⟩ : ProductId)=
    [⟨703,by decide⟩,⟨704,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨703,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨703,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨703,by decide⟩ : ProductId)=
    (⟨703,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨704,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨704,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨704,by decide⟩ : ProductId)=
    (⟨704,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2699 : RawRowAt 2699 := by
  change RawRowCertificate (⟨2699,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2699,by decide⟩ : ProductId) (⟨2699,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨703,by decide⟩,⟨704,by decide⟩] [⟨703,by decide⟩,⟨704,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨703,by decide⟩ : ProductId) (⟨703,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨704,by decide⟩ : ProductId) (⟨704,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2699

namespace Row2700

private theorem source_payload : productPayload (⟨2700,by decide⟩ : ProductId)=
    (⟨2700,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2700,by decide⟩ : ParentId)=
    [⟨705,by decide⟩,⟨706,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2700,by decide⟩ : ProductId)=
    [⟨705,by decide⟩,⟨706,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨705,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨705,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨705,by decide⟩ : ProductId)=
    (⟨705,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨706,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨706,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨706,by decide⟩ : ProductId)=
    (⟨706,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2700 : RawRowAt 2700 := by
  change RawRowCertificate (⟨2700,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2700,by decide⟩ : ProductId) (⟨2700,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨705,by decide⟩,⟨706,by decide⟩] [⟨705,by decide⟩,⟨706,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨705,by decide⟩ : ProductId) (⟨705,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨706,by decide⟩ : ProductId) (⟨706,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2700

namespace Row2701

private theorem source_payload : productPayload (⟨2701,by decide⟩ : ProductId)=
    (⟨2701,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2701,by decide⟩ : ParentId)=
    [⟨707,by decide⟩,⟨708,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2701,by decide⟩ : ProductId)=
    [⟨707,by decide⟩,⟨708,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨707,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨707,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨707,by decide⟩ : ProductId)=
    (⟨707,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨708,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨708,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨708,by decide⟩ : ProductId)=
    (⟨708,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2701 : RawRowAt 2701 := by
  change RawRowCertificate (⟨2701,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2701,by decide⟩ : ProductId) (⟨2701,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨707,by decide⟩,⟨708,by decide⟩] [⟨707,by decide⟩,⟨708,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨707,by decide⟩ : ProductId) (⟨707,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨708,by decide⟩ : ProductId) (⟨708,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2701

namespace Row2702

private theorem source_payload : productPayload (⟨2702,by decide⟩ : ProductId)=
    (⟨2702,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2702,by decide⟩ : ParentId)=
    [⟨709,by decide⟩,⟨710,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2702,by decide⟩ : ProductId)=
    [⟨709,by decide⟩,⟨710,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨709,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨709,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨709,by decide⟩ : ProductId)=
    (⟨709,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨710,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨710,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨710,by decide⟩ : ProductId)=
    (⟨710,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2702 : RawRowAt 2702 := by
  change RawRowCertificate (⟨2702,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2702,by decide⟩ : ProductId) (⟨2702,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨709,by decide⟩,⟨710,by decide⟩] [⟨709,by decide⟩,⟨710,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨709,by decide⟩ : ProductId) (⟨709,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨710,by decide⟩ : ProductId) (⟨710,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2702

namespace Row2703

private theorem source_payload : productPayload (⟨2703,by decide⟩ : ProductId)=
    (⟨2703,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2703,by decide⟩ : ParentId)=
    [⟨711,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2703,by decide⟩ : ProductId)=
    [⟨711,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨711,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨711,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨711,by decide⟩ : ProductId)=
    (⟨711,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2703 : RawRowAt 2703 := by
  change RawRowCertificate (⟨2703,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2703,by decide⟩ : ProductId) (⟨2703,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨711,by decide⟩] [⟨711,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨711,by decide⟩ : ProductId) (⟨711,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2703

theorem certified : RowBlock 168 := by
  change ∀ i : Fin 16, RawRowAt (2688+i.val)
  exact Fin.cases (Row2688.row_at_2688)
    (Fin.cases (Row2689.row_at_2689)
    (Fin.cases (Row2690.row_at_2690)
    (Fin.cases (Row2691.row_at_2691)
    (Fin.cases (Row2692.row_at_2692)
    (Fin.cases (Row2693.row_at_2693)
    (Fin.cases (Row2694.row_at_2694)
    (Fin.cases (Row2695.row_at_2695)
    (Fin.cases (Row2696.row_at_2696)
    (Fin.cases (Row2697.row_at_2697)
    (Fin.cases (Row2698.row_at_2698)
    (Fin.cases (Row2699.row_at_2699)
    (Fin.cases (Row2700.row_at_2700)
    (Fin.cases (Row2701.row_at_2701)
    (Fin.cases (Row2702.row_at_2702)
    (Fin.cases (Row2703.row_at_2703)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block168.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block168

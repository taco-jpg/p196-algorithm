import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2608 through 2623. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block163

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2608

private theorem source_payload : productPayload (⟨2608,by decide⟩ : ProductId)=
    (⟨2608,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2608,by decide⟩ : ParentId)=
    [⟨434,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2608,by decide⟩ : ProductId)=
    [⟨434,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨434,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨434,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨434,by decide⟩ : ProductId)=
    (⟨434,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2608 : RawRowAt 2608 := by
  change RawRowCertificate (⟨2608,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2608,by decide⟩ : ProductId) (⟨2608,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨434,by decide⟩] [⟨434,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨434,by decide⟩ : ProductId) (⟨434,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2608

namespace Row2609

private theorem source_payload : productPayload (⟨2609,by decide⟩ : ProductId)=
    (⟨2609,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2609,by decide⟩ : ParentId)=
    [⟨435,by decide⟩,⟨436,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2609,by decide⟩ : ProductId)=
    [⟨435,by decide⟩,⟨436,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨435,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨435,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨435,by decide⟩ : ProductId)=
    (⟨435,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨436,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨436,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨436,by decide⟩ : ProductId)=
    (⟨436,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2609 : RawRowAt 2609 := by
  change RawRowCertificate (⟨2609,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2609,by decide⟩ : ProductId) (⟨2609,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨435,by decide⟩,⟨436,by decide⟩] [⟨435,by decide⟩,⟨436,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨435,by decide⟩ : ProductId) (⟨435,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨436,by decide⟩ : ProductId) (⟨436,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2609

namespace Row2610

private theorem source_payload : productPayload (⟨2610,by decide⟩ : ProductId)=
    (⟨2610,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2610,by decide⟩ : ParentId)=
    [⟨437,by decide⟩,⟨438,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2610,by decide⟩ : ProductId)=
    [⟨437,by decide⟩,⟨438,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨437,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨437,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨437,by decide⟩ : ProductId)=
    (⟨437,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨438,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨438,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨438,by decide⟩ : ProductId)=
    (⟨438,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2610 : RawRowAt 2610 := by
  change RawRowCertificate (⟨2610,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2610,by decide⟩ : ProductId) (⟨2610,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨437,by decide⟩,⟨438,by decide⟩] [⟨437,by decide⟩,⟨438,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨437,by decide⟩ : ProductId) (⟨437,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨438,by decide⟩ : ProductId) (⟨438,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2610

namespace Row2611

private theorem source_payload : productPayload (⟨2611,by decide⟩ : ProductId)=
    (⟨2611,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2611,by decide⟩ : ParentId)=
    [⟨439,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2611,by decide⟩ : ProductId)=
    [⟨439,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨439,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨439,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨439,by decide⟩ : ProductId)=
    (⟨439,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2611 : RawRowAt 2611 := by
  change RawRowCertificate (⟨2611,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2611,by decide⟩ : ProductId) (⟨2611,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨439,by decide⟩] [⟨439,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨439,by decide⟩ : ProductId) (⟨439,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2611

namespace Row2612

private theorem source_payload : productPayload (⟨2612,by decide⟩ : ProductId)=
    (⟨2612,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2612,by decide⟩ : ParentId)=
    [⟨440,by decide⟩,⟨441,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2612,by decide⟩ : ProductId)=
    [⟨440,by decide⟩,⟨441,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨440,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨440,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨440,by decide⟩ : ProductId)=
    (⟨440,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨441,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨441,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨441,by decide⟩ : ProductId)=
    (⟨441,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2612 : RawRowAt 2612 := by
  change RawRowCertificate (⟨2612,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2612,by decide⟩ : ProductId) (⟨2612,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨440,by decide⟩,⟨441,by decide⟩] [⟨440,by decide⟩,⟨441,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨440,by decide⟩ : ProductId) (⟨440,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨441,by decide⟩ : ProductId) (⟨441,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2612

namespace Row2613

private theorem source_payload : productPayload (⟨2613,by decide⟩ : ProductId)=
    (⟨2613,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2613,by decide⟩ : ParentId)=
    [⟨442,by decide⟩,⟨443,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2613,by decide⟩ : ProductId)=
    [⟨442,by decide⟩,⟨443,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨442,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨442,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨442,by decide⟩ : ProductId)=
    (⟨442,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨443,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨443,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨443,by decide⟩ : ProductId)=
    (⟨443,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2613 : RawRowAt 2613 := by
  change RawRowCertificate (⟨2613,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2613,by decide⟩ : ProductId) (⟨2613,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨442,by decide⟩,⟨443,by decide⟩] [⟨442,by decide⟩,⟨443,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨442,by decide⟩ : ProductId) (⟨442,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨443,by decide⟩ : ProductId) (⟨443,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2613

namespace Row2614

private theorem source_payload : productPayload (⟨2614,by decide⟩ : ProductId)=
    (⟨2614,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2614,by decide⟩ : ParentId)=
    [⟨444,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2614,by decide⟩ : ProductId)=
    [⟨444,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨444,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨444,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨444,by decide⟩ : ProductId)=
    (⟨444,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2614 : RawRowAt 2614 := by
  change RawRowCertificate (⟨2614,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2614,by decide⟩ : ProductId) (⟨2614,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨444,by decide⟩] [⟨444,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨444,by decide⟩ : ProductId) (⟨444,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2614

namespace Row2615

private theorem source_payload : productPayload (⟨2615,by decide⟩ : ProductId)=
    (⟨2615,by decide⟩,⟨2,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2615,by decide⟩ : ParentId)=
    [⟨445,by decide⟩,⟨446,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2615,by decide⟩ : ProductId)=
    [⟨445,by decide⟩,⟨446,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨445,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨445,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨445,by decide⟩ : ProductId)=
    (⟨445,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨446,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨446,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨446,by decide⟩ : ProductId)=
    (⟨446,by decide⟩,⟨3,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨3,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2615 : RawRowAt 2615 := by
  change RawRowCertificate (⟨2615,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2615,by decide⟩ : ProductId) (⟨2615,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState)
    [⟨445,by decide⟩,⟨446,by decide⟩] [⟨445,by decide⟩,⟨446,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨445,by decide⟩ : ProductId) (⟨445,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨446,by decide⟩ : ProductId) (⟨446,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState) (⟨3,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2615

namespace Row2616

private theorem source_payload : productPayload (⟨2616,by decide⟩ : ProductId)=
    (⟨2616,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2616,by decide⟩ : ParentId)=
    [⟨447,by decide⟩,⟨448,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2616,by decide⟩ : ProductId)=
    [⟨447,by decide⟩,⟨448,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨447,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨447,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨447,by decide⟩ : ProductId)=
    (⟨447,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨448,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨448,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨448,by decide⟩ : ProductId)=
    (⟨448,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2616 : RawRowAt 2616 := by
  change RawRowCertificate (⟨2616,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2616,by decide⟩ : ProductId) (⟨2616,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨447,by decide⟩,⟨448,by decide⟩] [⟨447,by decide⟩,⟨448,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨447,by decide⟩ : ProductId) (⟨447,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨448,by decide⟩ : ProductId) (⟨448,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2616

namespace Row2617

private theorem source_payload : productPayload (⟨2617,by decide⟩ : ProductId)=
    (⟨2617,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2617,by decide⟩ : ParentId)=
    [⟨449,by decide⟩,⟨450,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2617,by decide⟩ : ProductId)=
    [⟨449,by decide⟩,⟨450,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨449,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨449,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨449,by decide⟩ : ProductId)=
    (⟨449,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨450,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨450,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨450,by decide⟩ : ProductId)=
    (⟨450,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2617 : RawRowAt 2617 := by
  change RawRowCertificate (⟨2617,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2617,by decide⟩ : ProductId) (⟨2617,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨449,by decide⟩,⟨450,by decide⟩] [⟨449,by decide⟩,⟨450,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨449,by decide⟩ : ProductId) (⟨449,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨450,by decide⟩ : ProductId) (⟨450,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2617

namespace Row2618

private theorem source_payload : productPayload (⟨2618,by decide⟩ : ProductId)=
    (⟨2618,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2618,by decide⟩ : ParentId)=
    [⟨451,by decide⟩,⟨452,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2618,by decide⟩ : ProductId)=
    [⟨451,by decide⟩,⟨452,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨451,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨451,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨451,by decide⟩ : ProductId)=
    (⟨451,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨452,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨452,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨452,by decide⟩ : ProductId)=
    (⟨452,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2618 : RawRowAt 2618 := by
  change RawRowCertificate (⟨2618,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2618,by decide⟩ : ProductId) (⟨2618,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨451,by decide⟩,⟨452,by decide⟩] [⟨451,by decide⟩,⟨452,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨451,by decide⟩ : ProductId) (⟨451,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨452,by decide⟩ : ProductId) (⟨452,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2618

namespace Row2619

private theorem source_payload : productPayload (⟨2619,by decide⟩ : ProductId)=
    (⟨2619,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2619,by decide⟩ : ParentId)=
    [⟨453,by decide⟩,⟨454,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2619,by decide⟩ : ProductId)=
    [⟨453,by decide⟩,⟨454,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨453,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨453,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨453,by decide⟩ : ProductId)=
    (⟨453,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨454,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨454,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨454,by decide⟩ : ProductId)=
    (⟨454,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2619 : RawRowAt 2619 := by
  change RawRowCertificate (⟨2619,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2619,by decide⟩ : ProductId) (⟨2619,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨453,by decide⟩,⟨454,by decide⟩] [⟨453,by decide⟩,⟨454,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨453,by decide⟩ : ProductId) (⟨453,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨454,by decide⟩ : ProductId) (⟨454,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2619

namespace Row2620

private theorem source_payload : productPayload (⟨2620,by decide⟩ : ProductId)=
    (⟨2620,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2620,by decide⟩ : ParentId)=
    [⟨455,by decide⟩,⟨456,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2620,by decide⟩ : ProductId)=
    [⟨455,by decide⟩,⟨456,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨455,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨455,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨455,by decide⟩ : ProductId)=
    (⟨455,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨456,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨456,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨456,by decide⟩ : ProductId)=
    (⟨456,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2620 : RawRowAt 2620 := by
  change RawRowCertificate (⟨2620,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2620,by decide⟩ : ProductId) (⟨2620,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨455,by decide⟩,⟨456,by decide⟩] [⟨455,by decide⟩,⟨456,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨455,by decide⟩ : ProductId) (⟨455,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨456,by decide⟩ : ProductId) (⟨456,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2620

namespace Row2621

private theorem source_payload : productPayload (⟨2621,by decide⟩ : ProductId)=
    (⟨2621,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2621,by decide⟩ : ParentId)=
    [⟨457,by decide⟩,⟨458,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2621,by decide⟩ : ProductId)=
    [⟨457,by decide⟩,⟨458,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨457,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨457,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨457,by decide⟩ : ProductId)=
    (⟨457,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨458,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨458,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨458,by decide⟩ : ProductId)=
    (⟨458,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2621 : RawRowAt 2621 := by
  change RawRowCertificate (⟨2621,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2621,by decide⟩ : ProductId) (⟨2621,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨457,by decide⟩,⟨458,by decide⟩] [⟨457,by decide⟩,⟨458,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨457,by decide⟩ : ProductId) (⟨457,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨458,by decide⟩ : ProductId) (⟨458,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2621

namespace Row2622

private theorem source_payload : productPayload (⟨2622,by decide⟩ : ProductId)=
    (⟨2622,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2622,by decide⟩ : ParentId)=
    [⟨459,by decide⟩,⟨460,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2622,by decide⟩ : ProductId)=
    [⟨459,by decide⟩,⟨460,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨459,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨459,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨459,by decide⟩ : ProductId)=
    (⟨459,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨460,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨460,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨460,by decide⟩ : ProductId)=
    (⟨460,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2622 : RawRowAt 2622 := by
  change RawRowCertificate (⟨2622,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2622,by decide⟩ : ProductId) (⟨2622,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨459,by decide⟩,⟨460,by decide⟩] [⟨459,by decide⟩,⟨460,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨459,by decide⟩ : ProductId) (⟨459,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨460,by decide⟩ : ProductId) (⟨460,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2622

namespace Row2623

private theorem source_payload : productPayload (⟨2623,by decide⟩ : ProductId)=
    (⟨2623,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2623,by decide⟩ : ParentId)=
    [⟨461,by decide⟩,⟨462,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2623,by decide⟩ : ProductId)=
    [⟨461,by decide⟩,⟨462,by decide⟩] := rfl

private def boundary115 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_115 : row (⟨115,by decide⟩ : BaseId)=boundary115 := rfl

private def boundary116 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_116 : row (⟨116,by decide⟩ : BaseId)=boundary116 := rfl

private theorem target_last_0 : parentHistory (⟨461,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨115,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨461,by decide⟩ : ParentId)=boundaryObservation boundary115 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_115
private theorem target_payload_0 : productPayload (⟨461,by decide⟩ : ProductId)=
    (⟨461,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary115) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary115)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨462,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨116,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨462,by decide⟩ : ParentId)=boundaryObservation boundary116 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_116
private theorem target_payload_1 : productPayload (⟨462,by decide⟩ : ProductId)=
    (⟨462,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary116) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary116)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2623 : RawRowAt 2623 := by
  change RawRowCertificate (⟨2623,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2623,by decide⟩ : ProductId) (⟨2623,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨461,by decide⟩,⟨462,by decide⟩] [⟨461,by decide⟩,⟨462,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨461,by decide⟩ : ProductId) (⟨461,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary115) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨462,by decide⟩ : ProductId) (⟨462,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary116) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2623

theorem certified : RowBlock 163 := by
  change ∀ i : Fin 16, RawRowAt (2608+i.val)
  exact Fin.cases (Row2608.row_at_2608)
    (Fin.cases (Row2609.row_at_2609)
    (Fin.cases (Row2610.row_at_2610)
    (Fin.cases (Row2611.row_at_2611)
    (Fin.cases (Row2612.row_at_2612)
    (Fin.cases (Row2613.row_at_2613)
    (Fin.cases (Row2614.row_at_2614)
    (Fin.cases (Row2615.row_at_2615)
    (Fin.cases (Row2616.row_at_2616)
    (Fin.cases (Row2617.row_at_2617)
    (Fin.cases (Row2618.row_at_2618)
    (Fin.cases (Row2619.row_at_2619)
    (Fin.cases (Row2620.row_at_2620)
    (Fin.cases (Row2621.row_at_2621)
    (Fin.cases (Row2622.row_at_2622)
    (Fin.cases (Row2623.row_at_2623)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block163.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block163

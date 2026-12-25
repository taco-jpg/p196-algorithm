import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2800 through 2815. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block175

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2800

private theorem source_payload : productPayload (⟨2800,by decide⟩ : ProductId)=
    (⟨2800,by decide⟩,⟨2,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2800,by decide⟩ : ParentId)=
    [⟨98,by decide⟩,⟨99,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2800,by decide⟩ : ProductId)=
    [⟨98,by decide⟩,⟨99,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨98,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨98,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨98,by decide⟩ : ProductId)=
    (⟨98,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨99,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨99,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨99,by decide⟩ : ProductId)=
    (⟨99,by decide⟩,⟨3,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨3,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2800 : RawRowAt 2800 := by
  change RawRowCertificate (⟨2800,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2800,by decide⟩ : ProductId) (⟨2800,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState)
    [⟨98,by decide⟩,⟨99,by decide⟩] [⟨98,by decide⟩,⟨99,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨98,by decide⟩ : ProductId) (⟨98,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨99,by decide⟩ : ProductId) (⟨99,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState) (⟨3,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2800

namespace Row2801

private theorem source_payload : productPayload (⟨2801,by decide⟩ : ProductId)=
    (⟨2801,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2801,by decide⟩ : ParentId)=
    [⟨100,by decide⟩,⟨101,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2801,by decide⟩ : ProductId)=
    [⟨100,by decide⟩,⟨101,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨100,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨100,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨100,by decide⟩ : ProductId)=
    (⟨100,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨101,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨101,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨101,by decide⟩ : ProductId)=
    (⟨101,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2801 : RawRowAt 2801 := by
  change RawRowCertificate (⟨2801,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2801,by decide⟩ : ProductId) (⟨2801,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨100,by decide⟩,⟨101,by decide⟩] [⟨100,by decide⟩,⟨101,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨100,by decide⟩ : ProductId) (⟨100,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨101,by decide⟩ : ProductId) (⟨101,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2801

namespace Row2802

private theorem source_payload : productPayload (⟨2802,by decide⟩ : ProductId)=
    (⟨2802,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2802,by decide⟩ : ParentId)=
    [⟨102,by decide⟩,⟨103,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2802,by decide⟩ : ProductId)=
    [⟨102,by decide⟩,⟨103,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨102,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨102,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨102,by decide⟩ : ProductId)=
    (⟨102,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨103,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨103,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨103,by decide⟩ : ProductId)=
    (⟨103,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2802 : RawRowAt 2802 := by
  change RawRowCertificate (⟨2802,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2802,by decide⟩ : ProductId) (⟨2802,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨102,by decide⟩,⟨103,by decide⟩] [⟨102,by decide⟩,⟨103,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨102,by decide⟩ : ProductId) (⟨102,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨103,by decide⟩ : ProductId) (⟨103,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2802

namespace Row2803

private theorem source_payload : productPayload (⟨2803,by decide⟩ : ProductId)=
    (⟨2803,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2803,by decide⟩ : ParentId)=
    [⟨104,by decide⟩,⟨105,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2803,by decide⟩ : ProductId)=
    [⟨104,by decide⟩,⟨105,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨104,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨104,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨104,by decide⟩ : ProductId)=
    (⟨104,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨105,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨105,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨105,by decide⟩ : ProductId)=
    (⟨105,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2803 : RawRowAt 2803 := by
  change RawRowCertificate (⟨2803,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2803,by decide⟩ : ProductId) (⟨2803,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨104,by decide⟩,⟨105,by decide⟩] [⟨104,by decide⟩,⟨105,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨104,by decide⟩ : ProductId) (⟨104,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨105,by decide⟩ : ProductId) (⟨105,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2803

namespace Row2804

private theorem source_payload : productPayload (⟨2804,by decide⟩ : ProductId)=
    (⟨2804,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2804,by decide⟩ : ParentId)=
    [⟨106,by decide⟩,⟨107,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2804,by decide⟩ : ProductId)=
    [⟨106,by decide⟩,⟨107,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨106,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨106,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨106,by decide⟩ : ProductId)=
    (⟨106,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨107,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨107,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨107,by decide⟩ : ProductId)=
    (⟨107,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2804 : RawRowAt 2804 := by
  change RawRowCertificate (⟨2804,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2804,by decide⟩ : ProductId) (⟨2804,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨106,by decide⟩,⟨107,by decide⟩] [⟨106,by decide⟩,⟨107,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨106,by decide⟩ : ProductId) (⟨106,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨107,by decide⟩ : ProductId) (⟨107,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2804

namespace Row2805

private theorem source_payload : productPayload (⟨2805,by decide⟩ : ProductId)=
    (⟨2805,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2805,by decide⟩ : ParentId)=
    [⟨108,by decide⟩,⟨109,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2805,by decide⟩ : ProductId)=
    [⟨108,by decide⟩,⟨109,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨108,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨108,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨108,by decide⟩ : ProductId)=
    (⟨108,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨109,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨109,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨109,by decide⟩ : ProductId)=
    (⟨109,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2805 : RawRowAt 2805 := by
  change RawRowCertificate (⟨2805,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2805,by decide⟩ : ProductId) (⟨2805,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨108,by decide⟩,⟨109,by decide⟩] [⟨108,by decide⟩,⟨109,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨108,by decide⟩ : ProductId) (⟨108,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨109,by decide⟩ : ProductId) (⟨109,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2805

namespace Row2806

private theorem source_payload : productPayload (⟨2806,by decide⟩ : ProductId)=
    (⟨2806,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2806,by decide⟩ : ParentId)=
    [⟨110,by decide⟩,⟨111,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2806,by decide⟩ : ProductId)=
    [⟨110,by decide⟩,⟨111,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨110,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨110,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨110,by decide⟩ : ProductId)=
    (⟨110,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨111,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨111,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨111,by decide⟩ : ProductId)=
    (⟨111,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2806 : RawRowAt 2806 := by
  change RawRowCertificate (⟨2806,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2806,by decide⟩ : ProductId) (⟨2806,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨110,by decide⟩,⟨111,by decide⟩] [⟨110,by decide⟩,⟨111,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨110,by decide⟩ : ProductId) (⟨110,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨111,by decide⟩ : ProductId) (⟨111,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2806

namespace Row2807

private theorem source_payload : productPayload (⟨2807,by decide⟩ : ProductId)=
    (⟨2807,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2807,by decide⟩ : ParentId)=
    [⟨112,by decide⟩,⟨113,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2807,by decide⟩ : ProductId)=
    [⟨112,by decide⟩,⟨113,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨112,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨112,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨112,by decide⟩ : ProductId)=
    (⟨112,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨113,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨113,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨113,by decide⟩ : ProductId)=
    (⟨113,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2807 : RawRowAt 2807 := by
  change RawRowCertificate (⟨2807,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2807,by decide⟩ : ProductId) (⟨2807,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨112,by decide⟩,⟨113,by decide⟩] [⟨112,by decide⟩,⟨113,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨112,by decide⟩ : ProductId) (⟨112,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨113,by decide⟩ : ProductId) (⟨113,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2807

namespace Row2808

private theorem source_payload : productPayload (⟨2808,by decide⟩ : ProductId)=
    (⟨2808,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2808,by decide⟩ : ParentId)=
    [⟨114,by decide⟩,⟨115,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2808,by decide⟩ : ProductId)=
    [⟨114,by decide⟩,⟨115,by decide⟩] := rfl

private def boundary115 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_115 : row (⟨115,by decide⟩ : BaseId)=boundary115 := rfl

private def boundary116 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_116 : row (⟨116,by decide⟩ : BaseId)=boundary116 := rfl

private theorem target_last_0 : parentHistory (⟨114,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨115,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨114,by decide⟩ : ParentId)=boundaryObservation boundary115 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_115
private theorem target_payload_0 : productPayload (⟨114,by decide⟩ : ProductId)=
    (⟨114,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary115) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary115)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨115,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨116,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨115,by decide⟩ : ParentId)=boundaryObservation boundary116 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_116
private theorem target_payload_1 : productPayload (⟨115,by decide⟩ : ProductId)=
    (⟨115,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary116) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary116)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2808 : RawRowAt 2808 := by
  change RawRowCertificate (⟨2808,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2808,by decide⟩ : ProductId) (⟨2808,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨114,by decide⟩,⟨115,by decide⟩] [⟨114,by decide⟩,⟨115,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨114,by decide⟩ : ProductId) (⟨114,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary115) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨115,by decide⟩ : ProductId) (⟨115,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary116) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2808

namespace Row2809

private theorem source_payload : productPayload (⟨2809,by decide⟩ : ProductId)=
    (⟨2809,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2809,by decide⟩ : ParentId)=
    [⟨116,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2809,by decide⟩ : ProductId)=
    [⟨116,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨116,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨116,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨116,by decide⟩ : ProductId)=
    (⟨116,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2809 : RawRowAt 2809 := by
  change RawRowCertificate (⟨2809,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2809,by decide⟩ : ProductId) (⟨2809,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨116,by decide⟩] [⟨116,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨116,by decide⟩ : ProductId) (⟨116,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2809

namespace Row2810

private theorem source_payload : productPayload (⟨2810,by decide⟩ : ProductId)=
    (⟨2810,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2810,by decide⟩ : ParentId)=
    [⟨117,by decide⟩,⟨118,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2810,by decide⟩ : ProductId)=
    [⟨117,by decide⟩,⟨118,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨117,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨117,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨117,by decide⟩ : ProductId)=
    (⟨117,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨118,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨118,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨118,by decide⟩ : ProductId)=
    (⟨118,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2810 : RawRowAt 2810 := by
  change RawRowCertificate (⟨2810,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2810,by decide⟩ : ProductId) (⟨2810,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨117,by decide⟩,⟨118,by decide⟩] [⟨117,by decide⟩,⟨118,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨117,by decide⟩ : ProductId) (⟨117,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨118,by decide⟩ : ProductId) (⟨118,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2810

namespace Row2811

private theorem source_payload : productPayload (⟨2811,by decide⟩ : ProductId)=
    (⟨2811,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2811,by decide⟩ : ParentId)=
    [⟨119,by decide⟩,⟨120,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2811,by decide⟩ : ProductId)=
    [⟨119,by decide⟩,⟨120,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨119,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨119,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨119,by decide⟩ : ProductId)=
    (⟨119,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨120,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨120,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨120,by decide⟩ : ProductId)=
    (⟨120,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2811 : RawRowAt 2811 := by
  change RawRowCertificate (⟨2811,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2811,by decide⟩ : ProductId) (⟨2811,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨119,by decide⟩,⟨120,by decide⟩] [⟨119,by decide⟩,⟨120,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨119,by decide⟩ : ProductId) (⟨119,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨120,by decide⟩ : ProductId) (⟨120,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2811

namespace Row2812

private theorem source_payload : productPayload (⟨2812,by decide⟩ : ProductId)=
    (⟨2812,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2812,by decide⟩ : ParentId)=
    [⟨121,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2812,by decide⟩ : ProductId)=
    [⟨121,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨121,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨121,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨121,by decide⟩ : ProductId)=
    (⟨121,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2812 : RawRowAt 2812 := by
  change RawRowCertificate (⟨2812,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2812,by decide⟩ : ProductId) (⟨2812,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨121,by decide⟩] [⟨121,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨121,by decide⟩ : ProductId) (⟨121,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2812

namespace Row2813

private theorem source_payload : productPayload (⟨2813,by decide⟩ : ProductId)=
    (⟨2813,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2813,by decide⟩ : ParentId)=
    [⟨122,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2813,by decide⟩ : ProductId)=
    [⟨122,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨122,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨122,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨122,by decide⟩ : ProductId)=
    (⟨122,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2813 : RawRowAt 2813 := by
  change RawRowCertificate (⟨2813,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2813,by decide⟩ : ProductId) (⟨2813,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨122,by decide⟩] [⟨122,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨122,by decide⟩ : ProductId) (⟨122,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2813

namespace Row2814

private theorem source_payload : productPayload (⟨2814,by decide⟩ : ProductId)=
    (⟨2814,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2814,by decide⟩ : ParentId)=
    [⟨123,by decide⟩,⟨124,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2814,by decide⟩ : ProductId)=
    [⟨123,by decide⟩,⟨124,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨123,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨123,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨123,by decide⟩ : ProductId)=
    (⟨123,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨124,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨124,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨124,by decide⟩ : ProductId)=
    (⟨124,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2814 : RawRowAt 2814 := by
  change RawRowCertificate (⟨2814,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2814,by decide⟩ : ProductId) (⟨2814,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨123,by decide⟩,⟨124,by decide⟩] [⟨123,by decide⟩,⟨124,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨123,by decide⟩ : ProductId) (⟨123,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨124,by decide⟩ : ProductId) (⟨124,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2814

namespace Row2815

private theorem source_payload : productPayload (⟨2815,by decide⟩ : ProductId)=
    (⟨2815,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2815,by decide⟩ : ParentId)=
    [⟨125,by decide⟩,⟨126,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2815,by decide⟩ : ProductId)=
    [⟨125,by decide⟩,⟨126,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨125,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨125,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨125,by decide⟩ : ProductId)=
    (⟨125,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨126,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨126,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨126,by decide⟩ : ProductId)=
    (⟨126,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2815 : RawRowAt 2815 := by
  change RawRowCertificate (⟨2815,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2815,by decide⟩ : ProductId) (⟨2815,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨125,by decide⟩,⟨126,by decide⟩] [⟨125,by decide⟩,⟨126,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨125,by decide⟩ : ProductId) (⟨125,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨126,by decide⟩ : ProductId) (⟨126,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2815

theorem certified : RowBlock 175 := by
  change ∀ i : Fin 16, RawRowAt (2800+i.val)
  exact Fin.cases (Row2800.row_at_2800)
    (Fin.cases (Row2801.row_at_2801)
    (Fin.cases (Row2802.row_at_2802)
    (Fin.cases (Row2803.row_at_2803)
    (Fin.cases (Row2804.row_at_2804)
    (Fin.cases (Row2805.row_at_2805)
    (Fin.cases (Row2806.row_at_2806)
    (Fin.cases (Row2807.row_at_2807)
    (Fin.cases (Row2808.row_at_2808)
    (Fin.cases (Row2809.row_at_2809)
    (Fin.cases (Row2810.row_at_2810)
    (Fin.cases (Row2811.row_at_2811)
    (Fin.cases (Row2812.row_at_2812)
    (Fin.cases (Row2813.row_at_2813)
    (Fin.cases (Row2814.row_at_2814)
    (Fin.cases (Row2815.row_at_2815)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block175.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block175

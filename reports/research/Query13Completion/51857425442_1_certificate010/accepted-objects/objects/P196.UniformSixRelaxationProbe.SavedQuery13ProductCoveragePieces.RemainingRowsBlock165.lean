import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2640 through 2655. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block165

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2640

private theorem source_payload : productPayload (⟨2640,by decide⟩ : ProductId)=
    (⟨2640,by decide⟩,⟨2,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2640,by decide⟩ : ParentId)=
    [⟨489,by decide⟩,⟨490,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2640,by decide⟩ : ProductId)=
    [⟨489,by decide⟩,⟨490,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨489,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨489,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨489,by decide⟩ : ProductId)=
    (⟨489,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨490,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨490,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨490,by decide⟩ : ProductId)=
    (⟨490,by decide⟩,⟨3,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨2,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨3,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2640 : RawRowAt 2640 := by
  change RawRowCertificate (⟨2640,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2640,by decide⟩ : ProductId) (⟨2640,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState)
    [⟨489,by decide⟩,⟨490,by decide⟩] [⟨489,by decide⟩,⟨490,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨489,by decide⟩ : ProductId) (⟨489,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨490,by decide⟩ : ProductId) (⟨490,by decide⟩ : ParentId) (⟨2,by decide⟩ : PackedState) (⟨3,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2640

namespace Row2641

private theorem source_payload : productPayload (⟨2641,by decide⟩ : ProductId)=
    (⟨2641,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2641,by decide⟩ : ParentId)=
    [⟨491,by decide⟩,⟨492,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2641,by decide⟩ : ProductId)=
    [⟨491,by decide⟩,⟨492,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨491,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨491,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨491,by decide⟩ : ProductId)=
    (⟨491,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨492,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨492,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨492,by decide⟩ : ProductId)=
    (⟨492,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2641 : RawRowAt 2641 := by
  change RawRowCertificate (⟨2641,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2641,by decide⟩ : ProductId) (⟨2641,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨491,by decide⟩,⟨492,by decide⟩] [⟨491,by decide⟩,⟨492,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨491,by decide⟩ : ProductId) (⟨491,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨492,by decide⟩ : ProductId) (⟨492,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2641

namespace Row2642

private theorem source_payload : productPayload (⟨2642,by decide⟩ : ProductId)=
    (⟨2642,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2642,by decide⟩ : ParentId)=
    [⟨493,by decide⟩,⟨494,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2642,by decide⟩ : ProductId)=
    [⟨493,by decide⟩,⟨494,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨493,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨493,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨493,by decide⟩ : ProductId)=
    (⟨493,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨494,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨494,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨494,by decide⟩ : ProductId)=
    (⟨494,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2642 : RawRowAt 2642 := by
  change RawRowCertificate (⟨2642,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2642,by decide⟩ : ProductId) (⟨2642,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨493,by decide⟩,⟨494,by decide⟩] [⟨493,by decide⟩,⟨494,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨493,by decide⟩ : ProductId) (⟨493,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨494,by decide⟩ : ProductId) (⟨494,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2642

namespace Row2643

private theorem source_payload : productPayload (⟨2643,by decide⟩ : ProductId)=
    (⟨2643,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2643,by decide⟩ : ParentId)=
    [⟨495,by decide⟩,⟨496,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2643,by decide⟩ : ProductId)=
    [⟨495,by decide⟩,⟨496,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨495,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨495,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨495,by decide⟩ : ProductId)=
    (⟨495,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨496,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨496,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨496,by decide⟩ : ProductId)=
    (⟨496,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2643 : RawRowAt 2643 := by
  change RawRowCertificate (⟨2643,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2643,by decide⟩ : ProductId) (⟨2643,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨495,by decide⟩,⟨496,by decide⟩] [⟨495,by decide⟩,⟨496,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨495,by decide⟩ : ProductId) (⟨495,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨496,by decide⟩ : ProductId) (⟨496,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2643

namespace Row2644

private theorem source_payload : productPayload (⟨2644,by decide⟩ : ProductId)=
    (⟨2644,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2644,by decide⟩ : ParentId)=
    [⟨497,by decide⟩,⟨498,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2644,by decide⟩ : ProductId)=
    [⟨497,by decide⟩,⟨498,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨497,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨497,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨497,by decide⟩ : ProductId)=
    (⟨497,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨498,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨498,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨498,by decide⟩ : ProductId)=
    (⟨498,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2644 : RawRowAt 2644 := by
  change RawRowCertificate (⟨2644,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2644,by decide⟩ : ProductId) (⟨2644,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨497,by decide⟩,⟨498,by decide⟩] [⟨497,by decide⟩,⟨498,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨497,by decide⟩ : ProductId) (⟨497,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨498,by decide⟩ : ProductId) (⟨498,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2644

namespace Row2645

private theorem source_payload : productPayload (⟨2645,by decide⟩ : ProductId)=
    (⟨2645,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2645,by decide⟩ : ParentId)=
    [⟨499,by decide⟩,⟨500,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2645,by decide⟩ : ProductId)=
    [⟨499,by decide⟩,⟨500,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨499,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨499,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨499,by decide⟩ : ProductId)=
    (⟨499,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨500,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨500,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨500,by decide⟩ : ProductId)=
    (⟨500,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2645 : RawRowAt 2645 := by
  change RawRowCertificate (⟨2645,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2645,by decide⟩ : ProductId) (⟨2645,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨499,by decide⟩,⟨500,by decide⟩] [⟨499,by decide⟩,⟨500,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨499,by decide⟩ : ProductId) (⟨499,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨500,by decide⟩ : ProductId) (⟨500,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2645

namespace Row2646

private theorem source_payload : productPayload (⟨2646,by decide⟩ : ProductId)=
    (⟨2646,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2646,by decide⟩ : ParentId)=
    [⟨501,by decide⟩,⟨502,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2646,by decide⟩ : ProductId)=
    [⟨501,by decide⟩,⟨502,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨501,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨501,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨501,by decide⟩ : ProductId)=
    (⟨501,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨502,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨502,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨502,by decide⟩ : ProductId)=
    (⟨502,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2646 : RawRowAt 2646 := by
  change RawRowCertificate (⟨2646,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2646,by decide⟩ : ProductId) (⟨2646,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨501,by decide⟩,⟨502,by decide⟩] [⟨501,by decide⟩,⟨502,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨501,by decide⟩ : ProductId) (⟨501,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨502,by decide⟩ : ProductId) (⟨502,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2646

namespace Row2647

private theorem source_payload : productPayload (⟨2647,by decide⟩ : ProductId)=
    (⟨2647,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2647,by decide⟩ : ParentId)=
    [⟨503,by decide⟩,⟨504,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2647,by decide⟩ : ProductId)=
    [⟨503,by decide⟩,⟨504,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨503,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨503,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨503,by decide⟩ : ProductId)=
    (⟨503,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨504,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨504,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨504,by decide⟩ : ProductId)=
    (⟨504,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2647 : RawRowAt 2647 := by
  change RawRowCertificate (⟨2647,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2647,by decide⟩ : ProductId) (⟨2647,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨503,by decide⟩,⟨504,by decide⟩] [⟨503,by decide⟩,⟨504,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨503,by decide⟩ : ProductId) (⟨503,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨504,by decide⟩ : ProductId) (⟨504,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2647

namespace Row2648

private theorem source_payload : productPayload (⟨2648,by decide⟩ : ProductId)=
    (⟨2648,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2648,by decide⟩ : ParentId)=
    [⟨505,by decide⟩,⟨506,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2648,by decide⟩ : ProductId)=
    [⟨505,by decide⟩,⟨506,by decide⟩] := rfl

private def boundary115 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_115 : row (⟨115,by decide⟩ : BaseId)=boundary115 := rfl

private def boundary116 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_116 : row (⟨116,by decide⟩ : BaseId)=boundary116 := rfl

private theorem target_last_0 : parentHistory (⟨505,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨115,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨505,by decide⟩ : ParentId)=boundaryObservation boundary115 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_115
private theorem target_payload_0 : productPayload (⟨505,by decide⟩ : ProductId)=
    (⟨505,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary115) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary115)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨506,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨116,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨506,by decide⟩ : ParentId)=boundaryObservation boundary116 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_116
private theorem target_payload_1 : productPayload (⟨506,by decide⟩ : ProductId)=
    (⟨506,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary116) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary116)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2648 : RawRowAt 2648 := by
  change RawRowCertificate (⟨2648,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2648,by decide⟩ : ProductId) (⟨2648,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨505,by decide⟩,⟨506,by decide⟩] [⟨505,by decide⟩,⟨506,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨505,by decide⟩ : ProductId) (⟨505,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary115) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨506,by decide⟩ : ProductId) (⟨506,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary116) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2648

namespace Row2649

private theorem source_payload : productPayload (⟨2649,by decide⟩ : ProductId)=
    (⟨2649,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2649,by decide⟩ : ParentId)=
    [⟨507,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2649,by decide⟩ : ProductId)=
    [⟨507,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨507,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨507,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨507,by decide⟩ : ProductId)=
    (⟨507,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2649 : RawRowAt 2649 := by
  change RawRowCertificate (⟨2649,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2649,by decide⟩ : ProductId) (⟨2649,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨507,by decide⟩] [⟨507,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨507,by decide⟩ : ProductId) (⟨507,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2649

namespace Row2650

private theorem source_payload : productPayload (⟨2650,by decide⟩ : ProductId)=
    (⟨2650,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2650,by decide⟩ : ParentId)=
    [⟨508,by decide⟩,⟨509,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2650,by decide⟩ : ProductId)=
    [⟨508,by decide⟩,⟨509,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨508,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨508,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨508,by decide⟩ : ProductId)=
    (⟨508,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨509,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨509,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨509,by decide⟩ : ProductId)=
    (⟨509,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2650 : RawRowAt 2650 := by
  change RawRowCertificate (⟨2650,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2650,by decide⟩ : ProductId) (⟨2650,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨508,by decide⟩,⟨509,by decide⟩] [⟨508,by decide⟩,⟨509,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨508,by decide⟩ : ProductId) (⟨508,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨509,by decide⟩ : ProductId) (⟨509,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2650

namespace Row2651

private theorem source_payload : productPayload (⟨2651,by decide⟩ : ProductId)=
    (⟨2651,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2651,by decide⟩ : ParentId)=
    [⟨510,by decide⟩,⟨511,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2651,by decide⟩ : ProductId)=
    [⟨510,by decide⟩,⟨511,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨510,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨510,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨510,by decide⟩ : ProductId)=
    (⟨510,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨511,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨511,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨511,by decide⟩ : ProductId)=
    (⟨511,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2651 : RawRowAt 2651 := by
  change RawRowCertificate (⟨2651,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2651,by decide⟩ : ProductId) (⟨2651,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨510,by decide⟩,⟨511,by decide⟩] [⟨510,by decide⟩,⟨511,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨510,by decide⟩ : ProductId) (⟨510,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨511,by decide⟩ : ProductId) (⟨511,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2651

namespace Row2652

private theorem source_payload : productPayload (⟨2652,by decide⟩ : ProductId)=
    (⟨2652,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2652,by decide⟩ : ParentId)=
    [⟨512,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2652,by decide⟩ : ProductId)=
    [⟨512,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨512,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨512,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨512,by decide⟩ : ProductId)=
    (⟨512,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2652 : RawRowAt 2652 := by
  change RawRowCertificate (⟨2652,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2652,by decide⟩ : ProductId) (⟨2652,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨512,by decide⟩] [⟨512,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨512,by decide⟩ : ProductId) (⟨512,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2652

namespace Row2653

private theorem source_payload : productPayload (⟨2653,by decide⟩ : ProductId)=
    (⟨2653,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2653,by decide⟩ : ParentId)=
    [⟨513,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2653,by decide⟩ : ProductId)=
    [⟨513,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨513,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨513,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨513,by decide⟩ : ProductId)=
    (⟨513,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2653 : RawRowAt 2653 := by
  change RawRowCertificate (⟨2653,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2653,by decide⟩ : ProductId) (⟨2653,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨513,by decide⟩] [⟨513,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨513,by decide⟩ : ProductId) (⟨513,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2653

namespace Row2654

private theorem source_payload : productPayload (⟨2654,by decide⟩ : ProductId)=
    (⟨2654,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2654,by decide⟩ : ParentId)=
    [⟨514,by decide⟩,⟨515,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2654,by decide⟩ : ProductId)=
    [⟨514,by decide⟩,⟨515,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨514,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨514,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨514,by decide⟩ : ProductId)=
    (⟨514,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨515,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨515,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨515,by decide⟩ : ProductId)=
    (⟨515,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2654 : RawRowAt 2654 := by
  change RawRowCertificate (⟨2654,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2654,by decide⟩ : ProductId) (⟨2654,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨514,by decide⟩,⟨515,by decide⟩] [⟨514,by decide⟩,⟨515,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨514,by decide⟩ : ProductId) (⟨514,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨515,by decide⟩ : ProductId) (⟨515,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2654

namespace Row2655

private theorem source_payload : productPayload (⟨2655,by decide⟩ : ProductId)=
    (⟨2655,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2655,by decide⟩ : ParentId)=
    [⟨516,by decide⟩,⟨517,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2655,by decide⟩ : ProductId)=
    [⟨516,by decide⟩,⟨517,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨516,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨516,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨516,by decide⟩ : ProductId)=
    (⟨516,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨517,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨517,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨517,by decide⟩ : ProductId)=
    (⟨517,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2655 : RawRowAt 2655 := by
  change RawRowCertificate (⟨2655,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2655,by decide⟩ : ProductId) (⟨2655,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨516,by decide⟩,⟨517,by decide⟩] [⟨516,by decide⟩,⟨517,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨516,by decide⟩ : ProductId) (⟨516,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨517,by decide⟩ : ProductId) (⟨517,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2655

theorem certified : RowBlock 165 := by
  change ∀ i : Fin 16, RawRowAt (2640+i.val)
  exact Fin.cases (Row2640.row_at_2640)
    (Fin.cases (Row2641.row_at_2641)
    (Fin.cases (Row2642.row_at_2642)
    (Fin.cases (Row2643.row_at_2643)
    (Fin.cases (Row2644.row_at_2644)
    (Fin.cases (Row2645.row_at_2645)
    (Fin.cases (Row2646.row_at_2646)
    (Fin.cases (Row2647.row_at_2647)
    (Fin.cases (Row2648.row_at_2648)
    (Fin.cases (Row2649.row_at_2649)
    (Fin.cases (Row2650.row_at_2650)
    (Fin.cases (Row2651.row_at_2651)
    (Fin.cases (Row2652.row_at_2652)
    (Fin.cases (Row2653.row_at_2653)
    (Fin.cases (Row2654.row_at_2654)
    (Fin.cases (Row2655.row_at_2655)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block165.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block165

import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2848 through 2863. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block178

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2848

private theorem source_payload : productPayload (⟨2848,by decide⟩ : ProductId)=
    (⟨2848,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2848,by decide⟩ : ParentId)=
    [⟨291,by decide⟩,⟨292,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2848,by decide⟩ : ProductId)=
    [⟨291,by decide⟩,⟨292,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨291,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨291,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨291,by decide⟩ : ProductId)=
    (⟨291,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨292,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨292,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨292,by decide⟩ : ProductId)=
    (⟨292,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2848 : RawRowAt 2848 := by
  change RawRowCertificate (⟨2848,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2848,by decide⟩ : ProductId) (⟨2848,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨291,by decide⟩,⟨292,by decide⟩] [⟨291,by decide⟩,⟨292,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨291,by decide⟩ : ProductId) (⟨291,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨292,by decide⟩ : ProductId) (⟨292,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2848

namespace Row2849

private theorem source_payload : productPayload (⟨2849,by decide⟩ : ProductId)=
    (⟨2849,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2849,by decide⟩ : ParentId)=
    [⟨293,by decide⟩,⟨294,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2849,by decide⟩ : ProductId)=
    [⟨293,by decide⟩,⟨294,by decide⟩] := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem target_last_0 : parentHistory (⟨293,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨121,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨293,by decide⟩ : ParentId)=boundaryObservation boundary121 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_121
private theorem target_payload_0 : productPayload (⟨293,by decide⟩ : ProductId)=
    (⟨293,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary121)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨294,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨122,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨294,by decide⟩ : ParentId)=boundaryObservation boundary122 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_122
private theorem target_payload_1 : productPayload (⟨294,by decide⟩ : ProductId)=
    (⟨294,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary122)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2849 : RawRowAt 2849 := by
  change RawRowCertificate (⟨2849,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2849,by decide⟩ : ProductId) (⟨2849,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨293,by decide⟩,⟨294,by decide⟩] [⟨293,by decide⟩,⟨294,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨293,by decide⟩ : ProductId) (⟨293,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary121) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨294,by decide⟩ : ProductId) (⟨294,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary122) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2849

namespace Row2850

private theorem source_payload : productPayload (⟨2850,by decide⟩ : ProductId)=
    (⟨2850,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2850,by decide⟩ : ParentId)=
    [⟨313,by decide⟩,⟨314,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2850,by decide⟩ : ProductId)=
    [⟨313,by decide⟩,⟨314,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨313,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨313,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨313,by decide⟩ : ProductId)=
    (⟨313,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨314,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨314,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨314,by decide⟩ : ProductId)=
    (⟨314,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2850 : RawRowAt 2850 := by
  change RawRowCertificate (⟨2850,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2850,by decide⟩ : ProductId) (⟨2850,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨313,by decide⟩,⟨314,by decide⟩] [⟨313,by decide⟩,⟨314,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨313,by decide⟩ : ProductId) (⟨313,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨314,by decide⟩ : ProductId) (⟨314,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2850

namespace Row2851

private theorem source_payload : productPayload (⟨2851,by decide⟩ : ProductId)=
    (⟨2851,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2851,by decide⟩ : ParentId)=
    [⟨315,by decide⟩,⟨316,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2851,by decide⟩ : ProductId)=
    [⟨315,by decide⟩,⟨316,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨315,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨315,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨315,by decide⟩ : ProductId)=
    (⟨315,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨316,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨316,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨316,by decide⟩ : ProductId)=
    (⟨316,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2851 : RawRowAt 2851 := by
  change RawRowCertificate (⟨2851,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2851,by decide⟩ : ProductId) (⟨2851,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨315,by decide⟩,⟨316,by decide⟩] [⟨315,by decide⟩,⟨316,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨315,by decide⟩ : ProductId) (⟨315,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨316,by decide⟩ : ProductId) (⟨316,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2851

namespace Row2852

private theorem source_payload : productPayload (⟨2852,by decide⟩ : ProductId)=
    (⟨2852,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2852,by decide⟩ : ParentId)=
    [⟨317,by decide⟩,⟨318,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2852,by decide⟩ : ProductId)=
    [⟨317,by decide⟩,⟨318,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨317,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨317,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨317,by decide⟩ : ProductId)=
    (⟨317,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨318,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨318,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨318,by decide⟩ : ProductId)=
    (⟨318,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2852 : RawRowAt 2852 := by
  change RawRowCertificate (⟨2852,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2852,by decide⟩ : ProductId) (⟨2852,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨317,by decide⟩,⟨318,by decide⟩] [⟨317,by decide⟩,⟨318,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨317,by decide⟩ : ProductId) (⟨317,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨318,by decide⟩ : ProductId) (⟨318,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2852

namespace Row2853

private theorem source_payload : productPayload (⟨2853,by decide⟩ : ProductId)=
    (⟨2853,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2853,by decide⟩ : ParentId)=
    [⟨319,by decide⟩,⟨320,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2853,by decide⟩ : ProductId)=
    [⟨319,by decide⟩,⟨320,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨319,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨319,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨319,by decide⟩ : ProductId)=
    (⟨319,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨320,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨320,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨320,by decide⟩ : ProductId)=
    (⟨320,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2853 : RawRowAt 2853 := by
  change RawRowCertificate (⟨2853,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2853,by decide⟩ : ProductId) (⟨2853,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨319,by decide⟩,⟨320,by decide⟩] [⟨319,by decide⟩,⟨320,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨319,by decide⟩ : ProductId) (⟨319,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨320,by decide⟩ : ProductId) (⟨320,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2853

namespace Row2854

private theorem source_payload : productPayload (⟨2854,by decide⟩ : ProductId)=
    (⟨2854,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2854,by decide⟩ : ParentId)=
    [⟨321,by decide⟩,⟨322,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2854,by decide⟩ : ProductId)=
    [⟨321,by decide⟩,⟨322,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨321,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨321,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨321,by decide⟩ : ProductId)=
    (⟨321,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨322,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨322,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨322,by decide⟩ : ProductId)=
    (⟨322,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2854 : RawRowAt 2854 := by
  change RawRowCertificate (⟨2854,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2854,by decide⟩ : ProductId) (⟨2854,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨321,by decide⟩,⟨322,by decide⟩] [⟨321,by decide⟩,⟨322,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨321,by decide⟩ : ProductId) (⟨321,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨322,by decide⟩ : ProductId) (⟨322,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2854

namespace Row2855

private theorem source_payload : productPayload (⟨2855,by decide⟩ : ProductId)=
    (⟨2855,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2855,by decide⟩ : ParentId)=
    [⟨323,by decide⟩,⟨324,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2855,by decide⟩ : ProductId)=
    [⟨323,by decide⟩,⟨324,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨323,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨323,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨323,by decide⟩ : ProductId)=
    (⟨323,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨324,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨324,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨324,by decide⟩ : ProductId)=
    (⟨324,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2855 : RawRowAt 2855 := by
  change RawRowCertificate (⟨2855,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2855,by decide⟩ : ProductId) (⟨2855,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨323,by decide⟩,⟨324,by decide⟩] [⟨323,by decide⟩,⟨324,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨323,by decide⟩ : ProductId) (⟨323,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨324,by decide⟩ : ProductId) (⟨324,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2855

namespace Row2856

private theorem source_payload : productPayload (⟨2856,by decide⟩ : ProductId)=
    (⟨2856,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2856,by decide⟩ : ParentId)=
    [⟨325,by decide⟩,⟨326,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2856,by decide⟩ : ProductId)=
    [⟨325,by decide⟩,⟨326,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨325,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨325,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨325,by decide⟩ : ProductId)=
    (⟨325,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨326,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨326,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨326,by decide⟩ : ProductId)=
    (⟨326,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2856 : RawRowAt 2856 := by
  change RawRowCertificate (⟨2856,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2856,by decide⟩ : ProductId) (⟨2856,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨325,by decide⟩,⟨326,by decide⟩] [⟨325,by decide⟩,⟨326,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨325,by decide⟩ : ProductId) (⟨325,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨326,by decide⟩ : ProductId) (⟨326,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2856

namespace Row2857

private theorem source_payload : productPayload (⟨2857,by decide⟩ : ProductId)=
    (⟨2857,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2857,by decide⟩ : ParentId)=
    [⟨348,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2857,by decide⟩ : ProductId)=
    [⟨348,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨348,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨348,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨348,by decide⟩ : ProductId)=
    (⟨348,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2857 : RawRowAt 2857 := by
  change RawRowCertificate (⟨2857,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2857,by decide⟩ : ProductId) (⟨2857,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨348,by decide⟩] [⟨348,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨348,by decide⟩ : ProductId) (⟨348,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2857

namespace Row2858

private theorem source_payload : productPayload (⟨2858,by decide⟩ : ProductId)=
    (⟨2858,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2858,by decide⟩ : ParentId)=
    [⟨349,by decide⟩,⟨350,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2858,by decide⟩ : ProductId)=
    [⟨349,by decide⟩,⟨350,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨349,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨349,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨349,by decide⟩ : ProductId)=
    (⟨349,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨350,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨350,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨350,by decide⟩ : ProductId)=
    (⟨350,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2858 : RawRowAt 2858 := by
  change RawRowCertificate (⟨2858,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2858,by decide⟩ : ProductId) (⟨2858,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨349,by decide⟩,⟨350,by decide⟩] [⟨349,by decide⟩,⟨350,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨349,by decide⟩ : ProductId) (⟨349,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨350,by decide⟩ : ProductId) (⟨350,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2858

namespace Row2859

private theorem source_payload : productPayload (⟨2859,by decide⟩ : ProductId)=
    (⟨2859,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2859,by decide⟩ : ParentId)=
    [⟨351,by decide⟩,⟨352,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2859,by decide⟩ : ProductId)=
    [⟨351,by decide⟩,⟨352,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨351,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨351,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨351,by decide⟩ : ProductId)=
    (⟨351,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨352,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨352,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨352,by decide⟩ : ProductId)=
    (⟨352,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2859 : RawRowAt 2859 := by
  change RawRowCertificate (⟨2859,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2859,by decide⟩ : ProductId) (⟨2859,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨351,by decide⟩,⟨352,by decide⟩] [⟨351,by decide⟩,⟨352,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨351,by decide⟩ : ProductId) (⟨351,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨352,by decide⟩ : ProductId) (⟨352,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2859

namespace Row2860

private theorem source_payload : productPayload (⟨2860,by decide⟩ : ProductId)=
    (⟨2860,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2860,by decide⟩ : ParentId)=
    [⟨353,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2860,by decide⟩ : ProductId)=
    [⟨353,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨353,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨353,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨353,by decide⟩ : ProductId)=
    (⟨353,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2860 : RawRowAt 2860 := by
  change RawRowCertificate (⟨2860,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2860,by decide⟩ : ProductId) (⟨2860,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨353,by decide⟩] [⟨353,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨353,by decide⟩ : ProductId) (⟨353,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2860

namespace Row2861

private theorem source_payload : productPayload (⟨2861,by decide⟩ : ProductId)=
    (⟨2861,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2861,by decide⟩ : ParentId)=
    [⟨354,by decide⟩,⟨355,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2861,by decide⟩ : ProductId)=
    [⟨354,by decide⟩,⟨355,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨354,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨354,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨354,by decide⟩ : ProductId)=
    (⟨354,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨355,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨355,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨355,by decide⟩ : ProductId)=
    (⟨355,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2861 : RawRowAt 2861 := by
  change RawRowCertificate (⟨2861,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2861,by decide⟩ : ProductId) (⟨2861,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨354,by decide⟩,⟨355,by decide⟩] [⟨354,by decide⟩,⟨355,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨354,by decide⟩ : ProductId) (⟨354,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨355,by decide⟩ : ProductId) (⟨355,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2861

namespace Row2862

private theorem source_payload : productPayload (⟨2862,by decide⟩ : ProductId)=
    (⟨2862,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2862,by decide⟩ : ParentId)=
    [⟨356,by decide⟩,⟨357,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2862,by decide⟩ : ProductId)=
    [⟨356,by decide⟩,⟨357,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨356,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨356,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨356,by decide⟩ : ProductId)=
    (⟨356,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨357,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨357,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨357,by decide⟩ : ProductId)=
    (⟨357,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2862 : RawRowAt 2862 := by
  change RawRowCertificate (⟨2862,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2862,by decide⟩ : ProductId) (⟨2862,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨356,by decide⟩,⟨357,by decide⟩] [⟨356,by decide⟩,⟨357,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨356,by decide⟩ : ProductId) (⟨356,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨357,by decide⟩ : ProductId) (⟨357,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2862

namespace Row2863

private theorem source_payload : productPayload (⟨2863,by decide⟩ : ProductId)=
    (⟨2863,by decide⟩,⟨28,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2863,by decide⟩ : ParentId)=
    [⟨358,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2863,by decide⟩ : ProductId)=
    [⟨358,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨358,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨358,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨358,by decide⟩ : ProductId)=
    (⟨358,by decide⟩,⟨42,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨28,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2863 : RawRowAt 2863 := by
  change RawRowCertificate (⟨2863,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2863,by decide⟩ : ProductId) (⟨2863,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState)
    [⟨358,by decide⟩] [⟨358,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨358,by decide⟩ : ProductId) (⟨358,by decide⟩ : ParentId) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2863

theorem certified : RowBlock 178 := by
  change ∀ i : Fin 16, RawRowAt (2848+i.val)
  exact Fin.cases (Row2848.row_at_2848)
    (Fin.cases (Row2849.row_at_2849)
    (Fin.cases (Row2850.row_at_2850)
    (Fin.cases (Row2851.row_at_2851)
    (Fin.cases (Row2852.row_at_2852)
    (Fin.cases (Row2853.row_at_2853)
    (Fin.cases (Row2854.row_at_2854)
    (Fin.cases (Row2855.row_at_2855)
    (Fin.cases (Row2856.row_at_2856)
    (Fin.cases (Row2857.row_at_2857)
    (Fin.cases (Row2858.row_at_2858)
    (Fin.cases (Row2859.row_at_2859)
    (Fin.cases (Row2860.row_at_2860)
    (Fin.cases (Row2861.row_at_2861)
    (Fin.cases (Row2862.row_at_2862)
    (Fin.cases (Row2863.row_at_2863)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block178.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block178

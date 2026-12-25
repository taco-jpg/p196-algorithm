import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2928 through 2943. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block183

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2928

private theorem source_payload : productPayload (⟨2928,by decide⟩ : ProductId)=
    (⟨2928,by decide⟩,⟨196,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2928,by decide⟩ : ParentId)=
    [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2743,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2928,by decide⟩ : ProductId)=
    [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2743,by decide⟩] := rfl

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private theorem target_last_0 : parentHistory (⟨2741,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨98,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2741,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_98
private theorem target_payload_0 : productPayload (⟨2741,by decide⟩ : ProductId)=
    (⟨2741,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2742,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨100,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2742,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_100
private theorem target_payload_1 : productPayload (⟨2742,by decide⟩ : ProductId)=
    (⟨2742,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2743,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨103,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2743,by decide⟩ : ParentId)=boundaryObservation boundary103 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_103
private theorem target_payload_2 : productPayload (⟨2743,by decide⟩ : ProductId)=
    (⟨2743,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary103) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2928 : RawRowAt 2928 := by
  change RawRowCertificate (⟨2928,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2928,by decide⟩ : ProductId) (⟨2928,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState)
    [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2743,by decide⟩] [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2743,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2741,by decide⟩ : ProductId) (⟨2741,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2742,by decide⟩ : ProductId) (⟨2742,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2743,by decide⟩ : ProductId) (⟨2743,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary103) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2928

namespace Row2929

private theorem source_payload : productPayload (⟨2929,by decide⟩ : ProductId)=
    (⟨2929,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2929,by decide⟩ : ParentId)=
    [⟨2931,by decide⟩,⟨1178,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2929,by decide⟩ : ProductId)=
    [⟨2931,by decide⟩,⟨1178,by decide⟩] := rfl

private def boundary25 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_25 : row (⟨25,by decide⟩ : BaseId)=boundary25 := rfl

private def boundary26 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_26 : row (⟨26,by decide⟩ : BaseId)=boundary26 := rfl

private theorem target_last_0 : parentHistory (⟨2931,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨25,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2931,by decide⟩ : ParentId)=boundaryObservation boundary25 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_25
private theorem target_payload_0 : productPayload (⟨2931,by decide⟩ : ProductId)=
    (⟨2931,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary25) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary25)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨1178,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨26,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨1178,by decide⟩ : ParentId)=boundaryObservation boundary26 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_26
private theorem target_payload_1 : productPayload (⟨1178,by decide⟩ : ProductId)=
    (⟨1178,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary26) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary26)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2929 : RawRowAt 2929 := by
  change RawRowCertificate (⟨2929,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2929,by decide⟩ : ProductId) (⟨2929,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2931,by decide⟩,⟨1178,by decide⟩] [⟨2931,by decide⟩,⟨1178,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2931,by decide⟩ : ProductId) (⟨2931,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary25) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨1178,by decide⟩ : ProductId) (⟨1178,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary26) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2929

namespace Row2930

private theorem source_payload : productPayload (⟨2930,by decide⟩ : ProductId)=
    (⟨2930,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2930,by decide⟩ : ParentId)=
    [⟨2932,by decide⟩,⟨1178,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2930,by decide⟩ : ProductId)=
    [⟨2932,by decide⟩,⟨1178,by decide⟩] := rfl

private def boundary25 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_25 : row (⟨25,by decide⟩ : BaseId)=boundary25 := rfl

private def boundary26 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_26 : row (⟨26,by decide⟩ : BaseId)=boundary26 := rfl

private theorem target_last_0 : parentHistory (⟨2932,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨25,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2932,by decide⟩ : ParentId)=boundaryObservation boundary25 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_25
private theorem target_payload_0 : productPayload (⟨2932,by decide⟩ : ProductId)=
    (⟨2932,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary25) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary25)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨1178,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨26,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨1178,by decide⟩ : ParentId)=boundaryObservation boundary26 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_26
private theorem target_payload_1 : productPayload (⟨1178,by decide⟩ : ProductId)=
    (⟨1178,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary26) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary26)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2930 : RawRowAt 2930 := by
  change RawRowCertificate (⟨2930,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2930,by decide⟩ : ProductId) (⟨2930,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2932,by decide⟩,⟨1178,by decide⟩] [⟨2932,by decide⟩,⟨1178,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2932,by decide⟩ : ProductId) (⟨2932,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary25) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨1178,by decide⟩ : ProductId) (⟨1178,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary26) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2930

namespace Row2931

private theorem source_payload : productPayload (⟨2931,by decide⟩ : ProductId)=
    (⟨2931,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2931,by decide⟩ : ParentId)=
    [⟨1956,by decide⟩,⟨1957,by decide⟩,⟨1959,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2931,by decide⟩ : ProductId)=
    [⟨1956,by decide⟩,⟨1957,by decide⟩,⟨1959,by decide⟩] := rfl

private def boundary44 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_44 : row (⟨44,by decide⟩ : BaseId)=boundary44 := rfl

private def boundary45 : Boundary :=
  ⟨⟨1,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_45 : row (⟨45,by decide⟩ : BaseId)=boundary45 := rfl

private def boundary49 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_49 : row (⟨49,by decide⟩ : BaseId)=boundary49 := rfl

private theorem target_last_0 : parentHistory (⟨1956,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨44,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨1956,by decide⟩ : ParentId)=boundaryObservation boundary44 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_44
private theorem target_payload_0 : productPayload (⟨1956,by decide⟩ : ProductId)=
    (⟨1956,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary44) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary44)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨1957,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨45,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨1957,by decide⟩ : ParentId)=boundaryObservation boundary45 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_45
private theorem target_payload_1 : productPayload (⟨1957,by decide⟩ : ProductId)=
    (⟨1957,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary45) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary45)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨1959,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨49,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨1959,by decide⟩ : ParentId)=boundaryObservation boundary49 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_49
private theorem target_payload_2 : productPayload (⟨1959,by decide⟩ : ProductId)=
    (⟨1959,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary49) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary49)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2931 : RawRowAt 2931 := by
  change RawRowCertificate (⟨2931,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2931,by decide⟩ : ProductId) (⟨2931,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨1956,by decide⟩,⟨1957,by decide⟩,⟨1959,by decide⟩] [⟨1956,by decide⟩,⟨1957,by decide⟩,⟨1959,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨1956,by decide⟩ : ProductId) (⟨1956,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary44) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨1957,by decide⟩ : ProductId) (⟨1957,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary45) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨1959,by decide⟩ : ProductId) (⟨1959,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary49) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2931

namespace Row2932

private theorem source_payload : productPayload (⟨2932,by decide⟩ : ProductId)=
    (⟨2932,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2932,by decide⟩ : ParentId)=
    [⟨1956,by decide⟩,⟨1959,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2932,by decide⟩ : ProductId)=
    [⟨1956,by decide⟩,⟨1959,by decide⟩] := rfl

private def boundary44 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_44 : row (⟨44,by decide⟩ : BaseId)=boundary44 := rfl

private def boundary49 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_49 : row (⟨49,by decide⟩ : BaseId)=boundary49 := rfl

private theorem target_last_0 : parentHistory (⟨1956,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨44,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨1956,by decide⟩ : ParentId)=boundaryObservation boundary44 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_44
private theorem target_payload_0 : productPayload (⟨1956,by decide⟩ : ProductId)=
    (⟨1956,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary44) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary44)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨1959,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨49,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨1959,by decide⟩ : ParentId)=boundaryObservation boundary49 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_49
private theorem target_payload_1 : productPayload (⟨1959,by decide⟩ : ProductId)=
    (⟨1959,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary49) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary49)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2932 : RawRowAt 2932 := by
  change RawRowCertificate (⟨2932,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2932,by decide⟩ : ProductId) (⟨2932,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨1956,by decide⟩,⟨1959,by decide⟩] [⟨1956,by decide⟩,⟨1959,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨1956,by decide⟩ : ProductId) (⟨1956,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary44) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨1959,by decide⟩ : ProductId) (⟨1959,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary49) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2932

namespace Row2933

private theorem source_payload : productPayload (⟨2933,by decide⟩ : ProductId)=
    (⟨2933,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2933,by decide⟩ : ParentId)=
    [⟨2936,by decide⟩,⟨2937,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2933,by decide⟩ : ProductId)=
    [⟨2936,by decide⟩,⟨2937,by decide⟩] := rfl

private def boundary60 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_60 : row (⟨60,by decide⟩ : BaseId)=boundary60 := rfl

private def boundary61 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_61 : row (⟨61,by decide⟩ : BaseId)=boundary61 := rfl

private theorem target_last_0 : parentHistory (⟨2936,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨60,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2936,by decide⟩ : ParentId)=boundaryObservation boundary60 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_60
private theorem target_payload_0 : productPayload (⟨2936,by decide⟩ : ProductId)=
    (⟨2936,by decide⟩,⟨196,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary60) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary60)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2937,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨61,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2937,by decide⟩ : ParentId)=boundaryObservation boundary61 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_61
private theorem target_payload_1 : productPayload (⟨2937,by decide⟩ : ProductId)=
    (⟨2937,by decide⟩,⟨196,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary61) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary61)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2933 : RawRowAt 2933 := by
  change RawRowCertificate (⟨2933,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2933,by decide⟩ : ProductId) (⟨2933,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2936,by decide⟩,⟨2937,by decide⟩] [⟨2936,by decide⟩,⟨2937,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2936,by decide⟩ : ProductId) (⟨2936,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary60) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2937,by decide⟩ : ProductId) (⟨2937,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary61) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2933

namespace Row2934

private theorem source_payload : productPayload (⟨2934,by decide⟩ : ProductId)=
    (⟨2934,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2934,by decide⟩ : ParentId)=
    [⟨2938,by decide⟩,⟨2937,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2934,by decide⟩ : ProductId)=
    [⟨2938,by decide⟩,⟨2937,by decide⟩] := rfl

private def boundary60 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_60 : row (⟨60,by decide⟩ : BaseId)=boundary60 := rfl

private def boundary61 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_61 : row (⟨61,by decide⟩ : BaseId)=boundary61 := rfl

private theorem target_last_0 : parentHistory (⟨2938,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨60,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2938,by decide⟩ : ParentId)=boundaryObservation boundary60 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_60
private theorem target_payload_0 : productPayload (⟨2938,by decide⟩ : ProductId)=
    (⟨2938,by decide⟩,⟨196,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary60) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary60)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2937,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨61,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2937,by decide⟩ : ParentId)=boundaryObservation boundary61 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_61
private theorem target_payload_1 : productPayload (⟨2937,by decide⟩ : ProductId)=
    (⟨2937,by decide⟩,⟨196,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary61) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary61)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2934 : RawRowAt 2934 := by
  change RawRowCertificate (⟨2934,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2934,by decide⟩ : ProductId) (⟨2934,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2938,by decide⟩,⟨2937,by decide⟩] [⟨2938,by decide⟩,⟨2937,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2938,by decide⟩ : ProductId) (⟨2938,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary60) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2937,by decide⟩ : ProductId) (⟨2937,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary61) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2934

namespace Row2935

private theorem source_payload : productPayload (⟨2935,by decide⟩ : ProductId)=
    (⟨2935,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2935,by decide⟩ : ParentId)=
    [⟨2939,by decide⟩,⟨2940,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2935,by decide⟩ : ProductId)=
    [⟨2939,by decide⟩,⟨2940,by decide⟩] := rfl

private def boundary60 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_60 : row (⟨60,by decide⟩ : BaseId)=boundary60 := rfl

private def boundary61 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_61 : row (⟨61,by decide⟩ : BaseId)=boundary61 := rfl

private theorem target_last_0 : parentHistory (⟨2939,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨60,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2939,by decide⟩ : ParentId)=boundaryObservation boundary60 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_60
private theorem target_payload_0 : productPayload (⟨2939,by decide⟩ : ProductId)=
    (⟨2939,by decide⟩,⟨196,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary60) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary60)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2940,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨61,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2940,by decide⟩ : ParentId)=boundaryObservation boundary61 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_61
private theorem target_payload_1 : productPayload (⟨2940,by decide⟩ : ProductId)=
    (⟨2940,by decide⟩,⟨196,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary61) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary61)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2935 : RawRowAt 2935 := by
  change RawRowCertificate (⟨2935,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2935,by decide⟩ : ProductId) (⟨2935,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2939,by decide⟩,⟨2940,by decide⟩] [⟨2939,by decide⟩,⟨2940,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2939,by decide⟩ : ProductId) (⟨2939,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary60) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2940,by decide⟩ : ProductId) (⟨2940,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary61) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2935

namespace Row2936

private theorem source_payload : productPayload (⟨2936,by decide⟩ : ProductId)=
    (⟨2936,by decide⟩,⟨196,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2936,by decide⟩ : ParentId)=
    [⟨2736,by decide⟩,⟨2941,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2936,by decide⟩ : ProductId)=
    [⟨2736,by decide⟩,⟨2941,by decide⟩] := rfl

private def boundary96 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private theorem target_last_0 : parentHistory (⟨2736,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨96,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2736,by decide⟩ : ParentId)=boundaryObservation boundary96 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_96
private theorem target_payload_0 : productPayload (⟨2736,by decide⟩ : ProductId)=
    (⟨2736,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary96) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary96)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2941,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨98,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2941,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_98
private theorem target_payload_1 : productPayload (⟨2941,by decide⟩ : ProductId)=
    (⟨2941,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2936 : RawRowAt 2936 := by
  change RawRowCertificate (⟨2936,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2936,by decide⟩ : ProductId) (⟨2936,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState)
    [⟨2736,by decide⟩,⟨2941,by decide⟩] [⟨2736,by decide⟩,⟨2941,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2736,by decide⟩ : ProductId) (⟨2736,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary96) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2941,by decide⟩ : ProductId) (⟨2941,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2936

namespace Row2937

private theorem source_payload : productPayload (⟨2937,by decide⟩ : ProductId)=
    (⟨2937,by decide⟩,⟨196,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2937,by decide⟩ : ParentId)=
    [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2942,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2937,by decide⟩ : ProductId)=
    [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2942,by decide⟩] := rfl

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private theorem target_last_0 : parentHistory (⟨2741,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨98,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2741,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_98
private theorem target_payload_0 : productPayload (⟨2741,by decide⟩ : ProductId)=
    (⟨2741,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2742,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨100,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2742,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_100
private theorem target_payload_1 : productPayload (⟨2742,by decide⟩ : ProductId)=
    (⟨2742,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2942,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨103,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2942,by decide⟩ : ParentId)=boundaryObservation boundary103 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_103
private theorem target_payload_2 : productPayload (⟨2942,by decide⟩ : ProductId)=
    (⟨2942,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary103) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2937 : RawRowAt 2937 := by
  change RawRowCertificate (⟨2937,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2937,by decide⟩ : ProductId) (⟨2937,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState)
    [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2942,by decide⟩] [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2942,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2741,by decide⟩ : ProductId) (⟨2741,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2742,by decide⟩ : ProductId) (⟨2742,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2942,by decide⟩ : ProductId) (⟨2942,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary103) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2937

namespace Row2938

private theorem source_payload : productPayload (⟨2938,by decide⟩ : ProductId)=
    (⟨2938,by decide⟩,⟨196,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2938,by decide⟩ : ParentId)=
    [⟨2736,by decide⟩,⟨2941,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2938,by decide⟩ : ProductId)=
    [⟨2736,by decide⟩,⟨2941,by decide⟩] := rfl

private def boundary96 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private theorem target_last_0 : parentHistory (⟨2736,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨96,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2736,by decide⟩ : ParentId)=boundaryObservation boundary96 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_96
private theorem target_payload_0 : productPayload (⟨2736,by decide⟩ : ProductId)=
    (⟨2736,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary96) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary96)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2941,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨98,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2941,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_98
private theorem target_payload_1 : productPayload (⟨2941,by decide⟩ : ProductId)=
    (⟨2941,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2938 : RawRowAt 2938 := by
  change RawRowCertificate (⟨2938,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2938,by decide⟩ : ProductId) (⟨2938,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState)
    [⟨2736,by decide⟩,⟨2941,by decide⟩] [⟨2736,by decide⟩,⟨2941,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2736,by decide⟩ : ProductId) (⟨2736,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary96) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2941,by decide⟩ : ProductId) (⟨2941,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2938

namespace Row2939

private theorem source_payload : productPayload (⟨2939,by decide⟩ : ProductId)=
    (⟨2939,by decide⟩,⟨196,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2939,by decide⟩ : ParentId)=
    [⟨2736,by decide⟩,⟨2941,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2939,by decide⟩ : ProductId)=
    [⟨2736,by decide⟩,⟨2941,by decide⟩] := rfl

private def boundary96 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private theorem target_last_0 : parentHistory (⟨2736,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨96,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2736,by decide⟩ : ParentId)=boundaryObservation boundary96 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_96
private theorem target_payload_0 : productPayload (⟨2736,by decide⟩ : ProductId)=
    (⟨2736,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary96) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary96)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2941,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨98,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2941,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_98
private theorem target_payload_1 : productPayload (⟨2941,by decide⟩ : ProductId)=
    (⟨2941,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2939 : RawRowAt 2939 := by
  change RawRowCertificate (⟨2939,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2939,by decide⟩ : ProductId) (⟨2939,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState)
    [⟨2736,by decide⟩,⟨2941,by decide⟩] [⟨2736,by decide⟩,⟨2941,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2736,by decide⟩ : ProductId) (⟨2736,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary96) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2941,by decide⟩ : ProductId) (⟨2941,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2939

namespace Row2940

private theorem source_payload : productPayload (⟨2940,by decide⟩ : ProductId)=
    (⟨2940,by decide⟩,⟨196,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2940,by decide⟩ : ParentId)=
    [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2942,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2940,by decide⟩ : ProductId)=
    [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2942,by decide⟩] := rfl

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private theorem target_last_0 : parentHistory (⟨2741,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨98,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2741,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_98
private theorem target_payload_0 : productPayload (⟨2741,by decide⟩ : ProductId)=
    (⟨2741,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2742,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨100,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2742,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_100
private theorem target_payload_1 : productPayload (⟨2742,by decide⟩ : ProductId)=
    (⟨2742,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2942,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨103,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2942,by decide⟩ : ParentId)=boundaryObservation boundary103 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_103
private theorem target_payload_2 : productPayload (⟨2942,by decide⟩ : ProductId)=
    (⟨2942,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary103) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2940 : RawRowAt 2940 := by
  change RawRowCertificate (⟨2940,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2940,by decide⟩ : ProductId) (⟨2940,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState)
    [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2942,by decide⟩] [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2942,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2741,by decide⟩ : ProductId) (⟨2741,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2742,by decide⟩ : ProductId) (⟨2742,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2942,by decide⟩ : ProductId) (⟨2942,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary103) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2940

namespace Row2941

private theorem source_payload : productPayload (⟨2941,by decide⟩ : ProductId)=
    (⟨2941,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2941,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2941,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2941 : RawRowAt 2941 := by
  change RawRowCertificate (⟨2941,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2941,by decide⟩ : ProductId) (⟨2941,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2941

namespace Row2942

private theorem source_payload : productPayload (⟨2942,by decide⟩ : ProductId)=
    (⟨2942,by decide⟩,⟨392,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2942,by decide⟩ : ParentId)=
    [⟨11,by decide⟩,⟨12,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2942,by decide⟩ : ProductId)=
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

theorem row_at_2942 : RawRowAt 2942 := by
  change RawRowCertificate (⟨2942,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2942,by decide⟩ : ProductId) (⟨2942,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState)
    [⟨11,by decide⟩,⟨12,by decide⟩] [⟨11,by decide⟩,⟨12,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨11,by decide⟩ : ProductId) (⟨11,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary133) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨12,by decide⟩ : ProductId) (⟨12,by decide⟩ : ParentId) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
      (boundaryObservation boundary134) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2942

namespace Row2943

private theorem source_payload : productPayload (⟨2943,by decide⟩ : ProductId)=
    (⟨2943,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2943,by decide⟩ : ParentId)=
    [⟨2944,by decide⟩,⟨2945,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2943,by decide⟩ : ProductId)=
    [⟨2944,by decide⟩,⟨2945,by decide⟩] := rfl

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

private theorem target_last_0 : parentHistory (⟨2944,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨0,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2944,by decide⟩ : ParentId)=boundaryObservation boundary0 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_0
private theorem target_payload_0 : productPayload (⟨2944,by decide⟩ : ProductId)=
    (⟨2944,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary0) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2945,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨1,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2945,by decide⟩ : ParentId)=boundaryObservation boundary1 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_1
private theorem target_payload_1 : productPayload (⟨2945,by decide⟩ : ProductId)=
    (⟨2945,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary1) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2943 : RawRowAt 2943 := by
  change RawRowCertificate (⟨2943,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2943,by decide⟩ : ProductId) (⟨2943,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2944,by decide⟩,⟨2945,by decide⟩] [⟨2944,by decide⟩,⟨2945,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2944,by decide⟩ : ProductId) (⟨2944,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary0) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2945,by decide⟩ : ProductId) (⟨2945,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary1) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2943

theorem certified : RowBlock 183 := by
  change ∀ i : Fin 16, RawRowAt (2928+i.val)
  exact Fin.cases (Row2928.row_at_2928)
    (Fin.cases (Row2929.row_at_2929)
    (Fin.cases (Row2930.row_at_2930)
    (Fin.cases (Row2931.row_at_2931)
    (Fin.cases (Row2932.row_at_2932)
    (Fin.cases (Row2933.row_at_2933)
    (Fin.cases (Row2934.row_at_2934)
    (Fin.cases (Row2935.row_at_2935)
    (Fin.cases (Row2936.row_at_2936)
    (Fin.cases (Row2937.row_at_2937)
    (Fin.cases (Row2938.row_at_2938)
    (Fin.cases (Row2939.row_at_2939)
    (Fin.cases (Row2940.row_at_2940)
    (Fin.cases (Row2941.row_at_2941)
    (Fin.cases (Row2942.row_at_2942)
    (Fin.cases (Row2943.row_at_2943)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block183.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block183

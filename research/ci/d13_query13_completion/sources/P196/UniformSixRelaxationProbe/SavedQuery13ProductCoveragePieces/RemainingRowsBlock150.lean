import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2400 through 2415. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block150

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2400

private theorem source_payload : productPayload (⟨2400,by decide⟩ : ProductId)=
    (⟨2400,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2400,by decide⟩ : ParentId)=
    [⟨2822,by decide⟩,⟨2823,by decide⟩,⟨2824,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2400,by decide⟩ : ProductId)=
    [⟨2822,by decide⟩,⟨2823,by decide⟩,⟨2824,by decide⟩] := rfl

private def boundary97 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_97 : row (⟨97,by decide⟩ : BaseId)=boundary97 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private theorem target_last_0 : parentHistory (⟨2822,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨97,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2822,by decide⟩ : ParentId)=boundaryObservation boundary97 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_97
private theorem target_payload_0 : productPayload (⟨2822,by decide⟩ : ProductId)=
    (⟨2822,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary97) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary97)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2823,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨101,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2823,by decide⟩ : ParentId)=boundaryObservation boundary101 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_101
private theorem target_payload_1 : productPayload (⟨2823,by decide⟩ : ProductId)=
    (⟨2823,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary101) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary101)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2824,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨104,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2824,by decide⟩ : ParentId)=boundaryObservation boundary104 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_104
private theorem target_payload_2 : productPayload (⟨2824,by decide⟩ : ProductId)=
    (⟨2824,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary104) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary104)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2400 : RawRowAt 2400 := by
  change RawRowCertificate (⟨2400,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2400,by decide⟩ : ProductId) (⟨2400,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2822,by decide⟩,⟨2823,by decide⟩,⟨2824,by decide⟩] [⟨2822,by decide⟩,⟨2823,by decide⟩,⟨2824,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2822,by decide⟩ : ProductId) (⟨2822,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary97) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2823,by decide⟩ : ProductId) (⟨2823,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary101) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2824,by decide⟩ : ProductId) (⟨2824,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary104) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2400

namespace Row2401

private theorem source_payload : productPayload (⟨2401,by decide⟩ : ProductId)=
    (⟨2401,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2401,by decide⟩ : ParentId)=
    [⟨2825,by decide⟩,⟨2826,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2401,by decide⟩ : ProductId)=
    [⟨2825,by decide⟩,⟨2826,by decide⟩] := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private theorem target_last_0 : parentHistory (⟨2825,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨101,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2825,by decide⟩ : ParentId)=boundaryObservation boundary101 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_101
private theorem target_payload_0 : productPayload (⟨2825,by decide⟩ : ProductId)=
    (⟨2825,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary101) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary101)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2826,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨104,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2826,by decide⟩ : ParentId)=boundaryObservation boundary104 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_104
private theorem target_payload_1 : productPayload (⟨2826,by decide⟩ : ProductId)=
    (⟨2826,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary104) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary104)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2401 : RawRowAt 2401 := by
  change RawRowCertificate (⟨2401,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2401,by decide⟩ : ProductId) (⟨2401,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2825,by decide⟩,⟨2826,by decide⟩] [⟨2825,by decide⟩,⟨2826,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2825,by decide⟩ : ProductId) (⟨2825,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary101) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2826,by decide⟩ : ProductId) (⟨2826,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary104) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2401

namespace Row2402

private theorem source_payload : productPayload (⟨2402,by decide⟩ : ProductId)=
    (⟨2402,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2402,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2402,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2402 : RawRowAt 2402 := by
  change RawRowCertificate (⟨2402,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2402,by decide⟩ : ProductId) (⟨2402,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2402

namespace Row2403

private theorem source_payload : productPayload (⟨2403,by decide⟩ : ProductId)=
    (⟨2403,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2403,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2403,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2403 : RawRowAt 2403 := by
  change RawRowCertificate (⟨2403,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2403,by decide⟩ : ProductId) (⟨2403,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2403

namespace Row2404

private theorem source_payload : productPayload (⟨2404,by decide⟩ : ProductId)=
    (⟨2404,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2404,by decide⟩ : ParentId)=
    [⟨2837,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2404,by decide⟩ : ProductId)=
    [⟨2837,by decide⟩] := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private theorem target_last_0 : parentHistory (⟨2837,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨105,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2837,by decide⟩ : ParentId)=boundaryObservation boundary105 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_105
private theorem target_payload_0 : productPayload (⟨2837,by decide⟩ : ProductId)=
    (⟨2837,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary105) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary105)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2404 : RawRowAt 2404 := by
  change RawRowCertificate (⟨2404,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2404,by decide⟩ : ProductId) (⟨2404,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2837,by decide⟩] [⟨2837,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2837,by decide⟩ : ProductId) (⟨2837,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2404

namespace Row2405

private theorem source_payload : productPayload (⟨2405,by decide⟩ : ProductId)=
    (⟨2405,by decide⟩,⟨1,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2405,by decide⟩ : ParentId)=
    [⟨2838,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2405,by decide⟩ : ProductId)=
    [⟨2838,by decide⟩] := rfl

private def boundary110 : Boundary :=
  ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private theorem target_last_0 : parentHistory (⟨2838,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨110,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2838,by decide⟩ : ParentId)=boundaryObservation boundary110 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_110
private theorem target_payload_0 : productPayload (⟨2838,by decide⟩ : ProductId)=
    (⟨2838,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨1,by decide⟩ : PackedState) (boundaryObservation boundary110) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨1,by decide⟩ : PackedState) (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2405 : RawRowAt 2405 := by
  change RawRowCertificate (⟨2405,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2405,by decide⟩ : ProductId) (⟨2405,by decide⟩ : ParentId) (⟨1,by decide⟩ : PackedState)
    [⟨2838,by decide⟩] [⟨2838,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2838,by decide⟩ : ProductId) (⟨2838,by decide⟩ : ParentId) (⟨1,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2405

namespace Row2406

private theorem source_payload : productPayload (⟨2406,by decide⟩ : ProductId)=
    (⟨2406,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2406,by decide⟩ : ParentId)=
    [⟨2839,by decide⟩,⟨2840,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2406,by decide⟩ : ProductId)=
    [⟨2839,by decide⟩,⟨2840,by decide⟩] := rfl

private def boundary109 : Boundary :=
  ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private def boundary110 : Boundary :=
  ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private theorem target_last_0 : parentHistory (⟨2839,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨109,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2839,by decide⟩ : ParentId)=boundaryObservation boundary109 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_109
private theorem target_payload_0 : productPayload (⟨2839,by decide⟩ : ProductId)=
    (⟨2839,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2840,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨110,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2840,by decide⟩ : ParentId)=boundaryObservation boundary110 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_110
private theorem target_payload_1 : productPayload (⟨2840,by decide⟩ : ProductId)=
    (⟨2840,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary110) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2406 : RawRowAt 2406 := by
  change RawRowCertificate (⟨2406,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2406,by decide⟩ : ProductId) (⟨2406,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2839,by decide⟩,⟨2840,by decide⟩] [⟨2839,by decide⟩,⟨2840,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2839,by decide⟩ : ProductId) (⟨2839,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2840,by decide⟩ : ProductId) (⟨2840,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2406

namespace Row2407

private theorem source_payload : productPayload (⟨2407,by decide⟩ : ProductId)=
    (⟨2407,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2407,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2407,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2407 : RawRowAt 2407 := by
  change RawRowCertificate (⟨2407,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2407,by decide⟩ : ProductId) (⟨2407,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2407

namespace Row2408

private theorem source_payload : productPayload (⟨2408,by decide⟩ : ProductId)=
    (⟨2408,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2408,by decide⟩ : ParentId)=
    [⟨2841,by decide⟩,⟨2842,by decide⟩,⟨2843,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2408,by decide⟩ : ProductId)=
    [⟨2841,by decide⟩,⟨2842,by decide⟩,⟨2843,by decide⟩] := rfl

private def boundary99 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary102 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private theorem target_last_0 : parentHistory (⟨2841,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨99,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2841,by decide⟩ : ParentId)=boundaryObservation boundary99 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_99
private theorem target_payload_0 : productPayload (⟨2841,by decide⟩ : ProductId)=
    (⟨2841,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary99) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary99)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2842,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨102,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2842,by decide⟩ : ParentId)=boundaryObservation boundary102 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_102
private theorem target_payload_1 : productPayload (⟨2842,by decide⟩ : ProductId)=
    (⟨2842,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary102) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary102)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2843,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨105,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2843,by decide⟩ : ParentId)=boundaryObservation boundary105 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_105
private theorem target_payload_2 : productPayload (⟨2843,by decide⟩ : ProductId)=
    (⟨2843,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary105) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary105)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2408 : RawRowAt 2408 := by
  change RawRowCertificate (⟨2408,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2408,by decide⟩ : ProductId) (⟨2408,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨2841,by decide⟩,⟨2842,by decide⟩,⟨2843,by decide⟩] [⟨2841,by decide⟩,⟨2842,by decide⟩,⟨2843,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2841,by decide⟩ : ProductId) (⟨2841,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary99) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2842,by decide⟩ : ProductId) (⟨2842,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary102) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2843,by decide⟩ : ProductId) (⟨2843,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary105) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2408

namespace Row2409

private theorem source_payload : productPayload (⟨2409,by decide⟩ : ProductId)=
    (⟨2409,by decide⟩,⟨196,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2409,by decide⟩ : ParentId)=
    [⟨2736,by decide⟩,⟨2737,by decide⟩,⟨2738,by decide⟩,⟨2739,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2409,by decide⟩ : ProductId)=
    [⟨2736,by decide⟩,⟨2737,by decide⟩,⟨2738,by decide⟩,⟨2739,by decide⟩] := rfl

private def boundary96 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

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

private theorem target_last_1 : parentHistory (⟨2737,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨98,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2737,by decide⟩ : ParentId)=boundaryObservation boundary98 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_98
private theorem target_payload_1 : productPayload (⟨2737,by decide⟩ : ProductId)=
    (⟨2737,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2738,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨100,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2738,by decide⟩ : ParentId)=boundaryObservation boundary100 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_100
private theorem target_payload_2 : productPayload (⟨2738,by decide⟩ : ProductId)=
    (⟨2738,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary100) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_3 : parentHistory (⟨2739,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨103,by decide⟩ : BaseId) := rfl
private theorem target_observation_3 : finalObservation (⟨2739,by decide⟩ : ParentId)=boundaryObservation boundary103 :=
  final_observation_of_lookups _ _ _ target_last_3 boundary_103
private theorem target_payload_3 : productPayload (⟨2739,by decide⟩ : ProductId)=
    (⟨2739,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_3 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary103) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2409 : RawRowAt 2409 := by
  change RawRowCertificate (⟨2409,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2409,by decide⟩ : ProductId) (⟨2409,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState)
    [⟨2736,by decide⟩,⟨2737,by decide⟩,⟨2738,by decide⟩,⟨2739,by decide⟩] [⟨2736,by decide⟩,⟨2737,by decide⟩,⟨2738,by decide⟩,⟨2739,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2736,by decide⟩ : ProductId) (⟨2736,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary96) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2737,by decide⟩ : ProductId) (⟨2737,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary98) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2738,by decide⟩ : ProductId) (⟨2738,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary100) target_payload_2 target_observation_2 transition_2)
    (LocalRows.cons (pair_of_lookups
      (⟨2739,by decide⟩ : ProductId) (⟨2739,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary103) target_payload_3 target_observation_3 transition_3)
    LocalRows.nil)))

end Row2409

namespace Row2410

private theorem source_payload : productPayload (⟨2410,by decide⟩ : ProductId)=
    (⟨2410,by decide⟩,⟨196,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2410,by decide⟩ : ParentId)=
    [⟨2741,by decide⟩,⟨2742,by decide⟩,⟨2743,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2410,by decide⟩ : ProductId)=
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

theorem row_at_2410 : RawRowAt 2410 := by
  change RawRowCertificate (⟨2410,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2410,by decide⟩ : ProductId) (⟨2410,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState)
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

end Row2410

namespace Row2411

private theorem source_payload : productPayload (⟨2411,by decide⟩ : ProductId)=
    (⟨2411,by decide⟩,⟨196,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2411,by decide⟩ : ParentId)=
    [⟨2744,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2411,by decide⟩ : ProductId)=
    [⟨2744,by decide⟩] := rfl

private def boundary106 : Boundary :=
  ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_106 : row (⟨106,by decide⟩ : BaseId)=boundary106 := rfl

private theorem target_last_0 : parentHistory (⟨2744,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨106,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2744,by decide⟩ : ParentId)=boundaryObservation boundary106 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_106
private theorem target_payload_0 : productPayload (⟨2744,by decide⟩ : ProductId)=
    (⟨2744,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary106) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary106)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2411 : RawRowAt 2411 := by
  change RawRowCertificate (⟨2411,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2411,by decide⟩ : ProductId) (⟨2411,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState)
    [⟨2744,by decide⟩] [⟨2744,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2744,by decide⟩ : ProductId) (⟨2744,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary106) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2411

namespace Row2412

private theorem source_payload : productPayload (⟨2412,by decide⟩ : ProductId)=
    (⟨2412,by decide⟩,⟨196,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2412,by decide⟩ : ParentId)=
    [⟨2745,by decide⟩,⟨2746,by decide⟩,⟨2747,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2412,by decide⟩ : ProductId)=
    [⟨2745,by decide⟩,⟨2746,by decide⟩,⟨2747,by decide⟩] := rfl

private def boundary97 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_97 : row (⟨97,by decide⟩ : BaseId)=boundary97 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private theorem target_last_0 : parentHistory (⟨2745,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨97,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2745,by decide⟩ : ParentId)=boundaryObservation boundary97 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_97
private theorem target_payload_0 : productPayload (⟨2745,by decide⟩ : ProductId)=
    (⟨2745,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary97) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary97)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2746,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨101,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2746,by decide⟩ : ParentId)=boundaryObservation boundary101 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_101
private theorem target_payload_1 : productPayload (⟨2746,by decide⟩ : ProductId)=
    (⟨2746,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary101) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary101)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2747,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨104,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2747,by decide⟩ : ParentId)=boundaryObservation boundary104 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_104
private theorem target_payload_2 : productPayload (⟨2747,by decide⟩ : ProductId)=
    (⟨2747,by decide⟩,⟨392,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary104) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨196,by decide⟩ : PackedState) (boundaryObservation boundary104)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2412 : RawRowAt 2412 := by
  change RawRowCertificate (⟨2412,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2412,by decide⟩ : ProductId) (⟨2412,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState)
    [⟨2745,by decide⟩,⟨2746,by decide⟩,⟨2747,by decide⟩] [⟨2745,by decide⟩,⟨2746,by decide⟩,⟨2747,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2745,by decide⟩ : ProductId) (⟨2745,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary97) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2746,by decide⟩ : ProductId) (⟨2746,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary101) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2747,by decide⟩ : ProductId) (⟨2747,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary104) target_payload_2 target_observation_2 transition_2)
    LocalRows.nil))

end Row2412

namespace Row2413

private theorem source_payload : productPayload (⟨2413,by decide⟩ : ProductId)=
    (⟨2413,by decide⟩,⟨196,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2413,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2413,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2413 : RawRowAt 2413 := by
  change RawRowCertificate (⟨2413,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2413,by decide⟩ : ProductId) (⟨2413,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2413

namespace Row2414

private theorem source_payload : productPayload (⟨2414,by decide⟩ : ProductId)=
    (⟨2414,by decide⟩,⟨196,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2414,by decide⟩ : ParentId)=
    [] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2414,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2414 : RawRowAt 2414 := by
  change RawRowCertificate (⟨2414,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2414,by decide⟩ : ProductId) (⟨2414,by decide⟩ : ParentId) (⟨196,by decide⟩ : PackedState)
    [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

end Row2414

namespace Row2415

private theorem source_payload : productPayload (⟨2415,by decide⟩ : ProductId)=
    (⟨2415,by decide⟩,⟨210,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2415,by decide⟩ : ParentId)=
    [⟨2775,by decide⟩,⟨2776,by decide⟩,⟨2777,by decide⟩,⟨2778,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2415,by decide⟩ : ProductId)=
    [⟨2775,by decide⟩,⟨2776,by decide⟩,⟨2777,by decide⟩,⟨2778,by decide⟩] := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary99 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary102 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private theorem target_last_0 : parentHistory (⟨2775,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨95,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨2775,by decide⟩ : ParentId)=boundaryObservation boundary95 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_95
private theorem target_payload_0 : productPayload (⟨2775,by decide⟩ : ProductId)=
    (⟨2775,by decide⟩,⟨28,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState) (boundaryObservation boundary95) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState) (boundaryObservation boundary95)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨2776,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨99,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨2776,by decide⟩ : ParentId)=boundaryObservation boundary99 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_99
private theorem target_payload_1 : productPayload (⟨2776,by decide⟩ : ProductId)=
    (⟨2776,by decide⟩,⟨28,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState) (boundaryObservation boundary99) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState) (boundaryObservation boundary99)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_2 : parentHistory (⟨2777,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨102,by decide⟩ : BaseId) := rfl
private theorem target_observation_2 : finalObservation (⟨2777,by decide⟩ : ParentId)=boundaryObservation boundary102 :=
  final_observation_of_lookups _ _ _ target_last_2 boundary_102
private theorem target_payload_2 : productPayload (⟨2777,by decide⟩ : ProductId)=
    (⟨2777,by decide⟩,⟨28,by decide⟩) := rfl
private theorem transition_2 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState) (boundaryObservation boundary102) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState) (boundaryObservation boundary102)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_3 : parentHistory (⟨2778,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨105,by decide⟩ : BaseId) := rfl
private theorem target_observation_3 : finalObservation (⟨2778,by decide⟩ : ParentId)=boundaryObservation boundary105 :=
  final_observation_of_lookups _ _ _ target_last_3 boundary_105
private theorem target_payload_3 : productPayload (⟨2778,by decide⟩ : ProductId)=
    (⟨2778,by decide⟩,⟨28,by decide⟩) := rfl
private theorem transition_3 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨210,by decide⟩ : PackedState) (boundaryObservation boundary105) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨210,by decide⟩ : PackedState) (boundaryObservation boundary105)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2415 : RawRowAt 2415 := by
  change RawRowCertificate (⟨2415,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2415,by decide⟩ : ProductId) (⟨2415,by decide⟩ : ParentId) (⟨210,by decide⟩ : PackedState)
    [⟨2775,by decide⟩,⟨2776,by decide⟩,⟨2777,by decide⟩,⟨2778,by decide⟩] [⟨2775,by decide⟩,⟨2776,by decide⟩,⟨2777,by decide⟩,⟨2778,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨2775,by decide⟩ : ProductId) (⟨2775,by decide⟩ : ParentId) (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary95) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨2776,by decide⟩ : ProductId) (⟨2776,by decide⟩ : ParentId) (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary99) target_payload_1 target_observation_1 transition_1)
    (LocalRows.cons (pair_of_lookups
      (⟨2777,by decide⟩ : ProductId) (⟨2777,by decide⟩ : ParentId) (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary102) target_payload_2 target_observation_2 transition_2)
    (LocalRows.cons (pair_of_lookups
      (⟨2778,by decide⟩ : ProductId) (⟨2778,by decide⟩ : ParentId) (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary105) target_payload_3 target_observation_3 transition_3)
    LocalRows.nil)))

end Row2415

theorem certified : RowBlock 150 := by
  change ∀ i : Fin 16, RawRowAt (2400+i.val)
  exact Fin.cases (Row2400.row_at_2400)
    (Fin.cases (Row2401.row_at_2401)
    (Fin.cases (Row2402.row_at_2402)
    (Fin.cases (Row2403.row_at_2403)
    (Fin.cases (Row2404.row_at_2404)
    (Fin.cases (Row2405.row_at_2405)
    (Fin.cases (Row2406.row_at_2406)
    (Fin.cases (Row2407.row_at_2407)
    (Fin.cases (Row2408.row_at_2408)
    (Fin.cases (Row2409.row_at_2409)
    (Fin.cases (Row2410.row_at_2410)
    (Fin.cases (Row2411.row_at_2411)
    (Fin.cases (Row2412.row_at_2412)
    (Fin.cases (Row2413.row_at_2413)
    (Fin.cases (Row2414.row_at_2414)
    (Fin.cases (Row2415.row_at_2415)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block150.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block150

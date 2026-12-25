import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only original missing rows 2784 through 2799. Large lookups are opaque; each transition check contains explicit numerical observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block174

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Row2784

private theorem source_payload : productPayload (⟨2784,by decide⟩ : ProductId)=
    (⟨2784,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2784,by decide⟩ : ParentId)=
    [⟨69,by decide⟩,⟨70,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2784,by decide⟩ : ProductId)=
    [⟨69,by decide⟩,⟨70,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨69,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨69,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨69,by decide⟩ : ProductId)=
    (⟨69,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨70,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨70,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨70,by decide⟩ : ProductId)=
    (⟨70,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2784 : RawRowAt 2784 := by
  change RawRowCertificate (⟨2784,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2784,by decide⟩ : ProductId) (⟨2784,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨69,by decide⟩,⟨70,by decide⟩] [⟨69,by decide⟩,⟨70,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨69,by decide⟩ : ProductId) (⟨69,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨70,by decide⟩ : ProductId) (⟨70,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2784

namespace Row2785

private theorem source_payload : productPayload (⟨2785,by decide⟩ : ProductId)=
    (⟨2785,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2785,by decide⟩ : ParentId)=
    [⟨71,by decide⟩,⟨72,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2785,by decide⟩ : ProductId)=
    [⟨71,by decide⟩,⟨72,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨71,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨71,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨71,by decide⟩ : ProductId)=
    (⟨71,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨72,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨72,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨72,by decide⟩ : ProductId)=
    (⟨72,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2785 : RawRowAt 2785 := by
  change RawRowCertificate (⟨2785,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2785,by decide⟩ : ProductId) (⟨2785,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨71,by decide⟩,⟨72,by decide⟩] [⟨71,by decide⟩,⟨72,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨71,by decide⟩ : ProductId) (⟨71,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨72,by decide⟩ : ProductId) (⟨72,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2785

namespace Row2786

private theorem source_payload : productPayload (⟨2786,by decide⟩ : ProductId)=
    (⟨2786,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2786,by decide⟩ : ParentId)=
    [⟨73,by decide⟩,⟨74,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2786,by decide⟩ : ProductId)=
    [⟨73,by decide⟩,⟨74,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨73,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨73,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨73,by decide⟩ : ProductId)=
    (⟨73,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨74,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨74,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨74,by decide⟩ : ProductId)=
    (⟨74,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2786 : RawRowAt 2786 := by
  change RawRowCertificate (⟨2786,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2786,by decide⟩ : ProductId) (⟨2786,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨73,by decide⟩,⟨74,by decide⟩] [⟨73,by decide⟩,⟨74,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨73,by decide⟩ : ProductId) (⟨73,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨74,by decide⟩ : ProductId) (⟨74,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2786

namespace Row2787

private theorem source_payload : productPayload (⟨2787,by decide⟩ : ProductId)=
    (⟨2787,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2787,by decide⟩ : ParentId)=
    [⟨75,by decide⟩,⟨76,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2787,by decide⟩ : ProductId)=
    [⟨75,by decide⟩,⟨76,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨75,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨75,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨75,by decide⟩ : ProductId)=
    (⟨75,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨76,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨76,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨76,by decide⟩ : ProductId)=
    (⟨76,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2787 : RawRowAt 2787 := by
  change RawRowCertificate (⟨2787,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2787,by decide⟩ : ProductId) (⟨2787,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨75,by decide⟩,⟨76,by decide⟩] [⟨75,by decide⟩,⟨76,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨75,by decide⟩ : ProductId) (⟨75,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨76,by decide⟩ : ProductId) (⟨76,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2787

namespace Row2788

private theorem source_payload : productPayload (⟨2788,by decide⟩ : ProductId)=
    (⟨2788,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2788,by decide⟩ : ParentId)=
    [⟨77,by decide⟩,⟨78,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2788,by decide⟩ : ProductId)=
    [⟨77,by decide⟩,⟨78,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨77,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨77,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨77,by decide⟩ : ProductId)=
    (⟨77,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨78,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨78,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨78,by decide⟩ : ProductId)=
    (⟨78,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2788 : RawRowAt 2788 := by
  change RawRowCertificate (⟨2788,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2788,by decide⟩ : ProductId) (⟨2788,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨77,by decide⟩,⟨78,by decide⟩] [⟨77,by decide⟩,⟨78,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨77,by decide⟩ : ProductId) (⟨77,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨78,by decide⟩ : ProductId) (⟨78,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2788

namespace Row2789

private theorem source_payload : productPayload (⟨2789,by decide⟩ : ProductId)=
    (⟨2789,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2789,by decide⟩ : ParentId)=
    [⟨79,by decide⟩,⟨80,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2789,by decide⟩ : ProductId)=
    [⟨79,by decide⟩,⟨80,by decide⟩] := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem target_last_0 : parentHistory (⟨79,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨131,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨79,by decide⟩ : ParentId)=boundaryObservation boundary131 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_131
private theorem target_payload_0 : productPayload (⟨79,by decide⟩ : ProductId)=
    (⟨79,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨80,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨132,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨80,by decide⟩ : ParentId)=boundaryObservation boundary132 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_132
private theorem target_payload_1 : productPayload (⟨80,by decide⟩ : ProductId)=
    (⟨80,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2789 : RawRowAt 2789 := by
  change RawRowCertificate (⟨2789,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2789,by decide⟩ : ProductId) (⟨2789,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨79,by decide⟩,⟨80,by decide⟩] [⟨79,by decide⟩,⟨80,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨79,by decide⟩ : ProductId) (⟨79,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨80,by decide⟩ : ProductId) (⟨80,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2789

namespace Row2790

private theorem source_payload : productPayload (⟨2790,by decide⟩ : ProductId)=
    (⟨2790,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2790,by decide⟩ : ParentId)=
    [⟨81,by decide⟩,⟨82,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2790,by decide⟩ : ProductId)=
    [⟨81,by decide⟩,⟨82,by decide⟩] := rfl

private def boundary115 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_115 : row (⟨115,by decide⟩ : BaseId)=boundary115 := rfl

private def boundary116 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_116 : row (⟨116,by decide⟩ : BaseId)=boundary116 := rfl

private theorem target_last_0 : parentHistory (⟨81,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨115,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨81,by decide⟩ : ParentId)=boundaryObservation boundary115 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_115
private theorem target_payload_0 : productPayload (⟨81,by decide⟩ : ProductId)=
    (⟨81,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary115) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary115)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨82,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨116,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨82,by decide⟩ : ParentId)=boundaryObservation boundary116 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_116
private theorem target_payload_1 : productPayload (⟨82,by decide⟩ : ProductId)=
    (⟨82,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary116) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary116)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2790 : RawRowAt 2790 := by
  change RawRowCertificate (⟨2790,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2790,by decide⟩ : ProductId) (⟨2790,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨81,by decide⟩,⟨82,by decide⟩] [⟨81,by decide⟩,⟨82,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨81,by decide⟩ : ProductId) (⟨81,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary115) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨82,by decide⟩ : ProductId) (⟨82,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary116) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2790

namespace Row2791

private theorem source_payload : productPayload (⟨2791,by decide⟩ : ProductId)=
    (⟨2791,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2791,by decide⟩ : ParentId)=
    [⟨83,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2791,by decide⟩ : ProductId)=
    [⟨83,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨83,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨83,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨83,by decide⟩ : ProductId)=
    (⟨83,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2791 : RawRowAt 2791 := by
  change RawRowCertificate (⟨2791,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2791,by decide⟩ : ProductId) (⟨2791,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨83,by decide⟩] [⟨83,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨83,by decide⟩ : ProductId) (⟨83,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2791

namespace Row2792

private theorem source_payload : productPayload (⟨2792,by decide⟩ : ProductId)=
    (⟨2792,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2792,by decide⟩ : ParentId)=
    [⟨84,by decide⟩,⟨85,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2792,by decide⟩ : ProductId)=
    [⟨84,by decide⟩,⟨85,by decide⟩] := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem target_last_0 : parentHistory (⟨84,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨123,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨84,by decide⟩ : ParentId)=boundaryObservation boundary123 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_123
private theorem target_payload_0 : productPayload (⟨84,by decide⟩ : ProductId)=
    (⟨84,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary123) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary123)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨85,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨124,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨85,by decide⟩ : ParentId)=boundaryObservation boundary124 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_124
private theorem target_payload_1 : productPayload (⟨85,by decide⟩ : ProductId)=
    (⟨85,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary124) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary124)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2792 : RawRowAt 2792 := by
  change RawRowCertificate (⟨2792,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2792,by decide⟩ : ProductId) (⟨2792,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨84,by decide⟩,⟨85,by decide⟩] [⟨84,by decide⟩,⟨85,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨84,by decide⟩ : ProductId) (⟨84,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary123) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨85,by decide⟩ : ProductId) (⟨85,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary124) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2792

namespace Row2793

private theorem source_payload : productPayload (⟨2793,by decide⟩ : ProductId)=
    (⟨2793,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2793,by decide⟩ : ParentId)=
    [⟨86,by decide⟩,⟨87,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2793,by decide⟩ : ProductId)=
    [⟨86,by decide⟩,⟨87,by decide⟩] := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private theorem target_last_0 : parentHistory (⟨86,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨129,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨86,by decide⟩ : ParentId)=boundaryObservation boundary129 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_129
private theorem target_payload_0 : productPayload (⟨86,by decide⟩ : ProductId)=
    (⟨86,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary129) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary129)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨87,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨130,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨87,by decide⟩ : ParentId)=boundaryObservation boundary130 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_130
private theorem target_payload_1 : productPayload (⟨87,by decide⟩ : ProductId)=
    (⟨87,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary130) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary130)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2793 : RawRowAt 2793 := by
  change RawRowCertificate (⟨2793,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2793,by decide⟩ : ProductId) (⟨2793,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨86,by decide⟩,⟨87,by decide⟩] [⟨86,by decide⟩,⟨87,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨86,by decide⟩ : ProductId) (⟨86,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary129) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨87,by decide⟩ : ProductId) (⟨87,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary130) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2793

namespace Row2794

private theorem source_payload : productPayload (⟨2794,by decide⟩ : ProductId)=
    (⟨2794,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2794,by decide⟩ : ParentId)=
    [⟨88,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2794,by decide⟩ : ProductId)=
    [⟨88,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨88,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨88,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨88,by decide⟩ : ProductId)=
    (⟨88,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2794 : RawRowAt 2794 := by
  change RawRowCertificate (⟨2794,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2794,by decide⟩ : ProductId) (⟨2794,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨88,by decide⟩] [⟨88,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨88,by decide⟩ : ProductId) (⟨88,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2794

namespace Row2795

private theorem source_payload : productPayload (⟨2795,by decide⟩ : ProductId)=
    (⟨2795,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2795,by decide⟩ : ParentId)=
    [⟨89,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2795,by decide⟩ : ProductId)=
    [⟨89,by decide⟩] := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem target_last_0 : parentHistory (⟨89,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨119,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨89,by decide⟩ : ParentId)=boundaryObservation boundary119 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_119
private theorem target_payload_0 : productPayload (⟨89,by decide⟩ : ProductId)=
    (⟨89,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary119)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2795 : RawRowAt 2795 := by
  change RawRowCertificate (⟨2795,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2795,by decide⟩ : ProductId) (⟨2795,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨89,by decide⟩] [⟨89,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨89,by decide⟩ : ProductId) (⟨89,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary119) target_payload_0 target_observation_0 transition_0)
    LocalRows.nil

end Row2795

namespace Row2796

private theorem source_payload : productPayload (⟨2796,by decide⟩ : ProductId)=
    (⟨2796,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2796,by decide⟩ : ParentId)=
    [⟨90,by decide⟩,⟨91,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2796,by decide⟩ : ProductId)=
    [⟨90,by decide⟩,⟨91,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨90,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨90,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨90,by decide⟩ : ProductId)=
    (⟨90,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨91,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨91,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨91,by decide⟩ : ProductId)=
    (⟨91,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2796 : RawRowAt 2796 := by
  change RawRowCertificate (⟨2796,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2796,by decide⟩ : ProductId) (⟨2796,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨90,by decide⟩,⟨91,by decide⟩] [⟨90,by decide⟩,⟨91,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨90,by decide⟩ : ProductId) (⟨90,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨91,by decide⟩ : ProductId) (⟨91,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2796

namespace Row2797

private theorem source_payload : productPayload (⟨2797,by decide⟩ : ProductId)=
    (⟨2797,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2797,by decide⟩ : ParentId)=
    [⟨92,by decide⟩,⟨93,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2797,by decide⟩ : ProductId)=
    [⟨92,by decide⟩,⟨93,by decide⟩] := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem target_last_0 : parentHistory (⟨92,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨117,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨92,by decide⟩ : ParentId)=boundaryObservation boundary117 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_117
private theorem target_payload_0 : productPayload (⟨92,by decide⟩ : ProductId)=
    (⟨92,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨93,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨118,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨93,by decide⟩ : ParentId)=boundaryObservation boundary118 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_118
private theorem target_payload_1 : productPayload (⟨93,by decide⟩ : ProductId)=
    (⟨93,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2797 : RawRowAt 2797 := by
  change RawRowCertificate (⟨2797,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2797,by decide⟩ : ProductId) (⟨2797,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨92,by decide⟩,⟨93,by decide⟩] [⟨92,by decide⟩,⟨93,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨92,by decide⟩ : ProductId) (⟨92,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨93,by decide⟩ : ProductId) (⟨93,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2797

namespace Row2798

private theorem source_payload : productPayload (⟨2798,by decide⟩ : ProductId)=
    (⟨2798,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2798,by decide⟩ : ParentId)=
    [⟨94,by decide⟩,⟨95,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2798,by decide⟩ : ProductId)=
    [⟨94,by decide⟩,⟨95,by decide⟩] := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem target_last_0 : parentHistory (⟨94,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨125,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨94,by decide⟩ : ParentId)=boundaryObservation boundary125 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_125
private theorem target_payload_0 : productPayload (⟨94,by decide⟩ : ProductId)=
    (⟨94,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨95,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨126,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨95,by decide⟩ : ParentId)=boundaryObservation boundary126 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_126
private theorem target_payload_1 : productPayload (⟨95,by decide⟩ : ProductId)=
    (⟨95,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2798 : RawRowAt 2798 := by
  change RawRowCertificate (⟨2798,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2798,by decide⟩ : ProductId) (⟨2798,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨94,by decide⟩,⟨95,by decide⟩] [⟨94,by decide⟩,⟨95,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨94,by decide⟩ : ProductId) (⟨94,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨95,by decide⟩ : ProductId) (⟨95,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2798

namespace Row2799

private theorem source_payload : productPayload (⟨2799,by decide⟩ : ProductId)=
    (⟨2799,by decide⟩,⟨0,by decide⟩) := rfl
private theorem source_parent_outgoing : parentOutgoing (⟨2799,by decide⟩ : ParentId)=
    [⟨96,by decide⟩,⟨97,by decide⟩] := rfl
private theorem source_product_outgoing : productOutgoing (⟨2799,by decide⟩ : ProductId)=
    [⟨96,by decide⟩,⟨97,by decide⟩] := rfl

private def boundary113 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_113 : row (⟨113,by decide⟩ : BaseId)=boundary113 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem target_last_0 : parentHistory (⟨96,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨113,by decide⟩ : BaseId) := rfl
private theorem target_observation_0 : finalObservation (⟨96,by decide⟩ : ParentId)=boundaryObservation boundary113 :=
  final_observation_of_lookups _ _ _ target_last_0 boundary_113
private theorem target_payload_0 : productPayload (⟨96,by decide⟩ : ProductId)=
    (⟨96,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_0 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary113)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

private theorem target_last_1 : parentHistory (⟨97,by decide⟩ : ParentId) FiniteRetainedHistoryFold.lastIndex=
    (⟨114,by decide⟩ : BaseId) := rfl
private theorem target_observation_1 : finalObservation (⟨97,by decide⟩ : ParentId)=boundaryObservation boundary114 :=
  final_observation_of_lookups _ _ _ target_last_1 boundary_114
private theorem target_payload_1 : productPayload (⟨97,by decide⟩ : ProductId)=
    (⟨97,by decide⟩,⟨0,by decide⟩) := rfl
private theorem transition_1 :
    FiniteTenRowGapMonitor.packedMonitorOK (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114) ∧
    FiniteTenRowGapMonitor.packedDelta (⟨0,by decide⟩ : PackedState) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem row_at_2799 : RawRowAt 2799 := by
  change RawRowCertificate (⟨2799,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2799,by decide⟩ : ProductId) (⟨2799,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState)
    [⟨96,by decide⟩,⟨97,by decide⟩] [⟨96,by decide⟩,⟨97,by decide⟩]
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.cons (pair_of_lookups
      (⟨96,by decide⟩ : ProductId) (⟨96,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary113) target_payload_0 target_observation_0 transition_0)
    (LocalRows.cons (pair_of_lookups
      (⟨97,by decide⟩ : ProductId) (⟨97,by decide⟩ : ParentId) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114) target_payload_1 target_observation_1 transition_1)
    LocalRows.nil)

end Row2799

theorem certified : RowBlock 174 := by
  change ∀ i : Fin 16, RawRowAt (2784+i.val)
  exact Fin.cases (Row2784.row_at_2784)
    (Fin.cases (Row2785.row_at_2785)
    (Fin.cases (Row2786.row_at_2786)
    (Fin.cases (Row2787.row_at_2787)
    (Fin.cases (Row2788.row_at_2788)
    (Fin.cases (Row2789.row_at_2789)
    (Fin.cases (Row2790.row_at_2790)
    (Fin.cases (Row2791.row_at_2791)
    (Fin.cases (Row2792.row_at_2792)
    (Fin.cases (Row2793.row_at_2793)
    (Fin.cases (Row2794.row_at_2794)
    (Fin.cases (Row2795.row_at_2795)
    (Fin.cases (Row2796.row_at_2796)
    (Fin.cases (Row2797.row_at_2797)
    (Fin.cases (Row2798.row_at_2798)
    (Fin.cases (Row2799.row_at_2799)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block174.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingRows.Block174

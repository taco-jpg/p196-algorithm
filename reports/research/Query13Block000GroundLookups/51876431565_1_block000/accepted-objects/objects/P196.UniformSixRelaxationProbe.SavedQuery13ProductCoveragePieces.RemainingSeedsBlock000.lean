import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedStepComposition
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedZeroCanonicalLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block000

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed0

private theorem seed_lookup : canonicalSeed (⟨0,by decide⟩ : ParentId)=(⟨0,by decide⟩ : ProductId) := UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedZeroCanonicalLookup.canonical_seed_zero
private theorem payload_lookup : productPayload (⟨0,by decide⟩ : ProductId)=(⟨0,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary60 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_60 : row (⟨60,by decide⟩ : BaseId)=boundary60 := rfl

private def boundary96 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary120 : Boundary :=
  ⟨⟨4,by decide⟩,⟨10,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_120 : row (⟨120,by decide⟩ : BaseId)=boundary120 := rfl

private theorem history0 : parentHistory (⟨0,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨0,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨0,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨0,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨0,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨0,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨0,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨96,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨0,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary96 :=
  observation_of_lookups _ _ _ _ history3 boundary_96

private theorem history4 : parentHistory (⟨0,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨120,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨0,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary120 :=
  observation_of_lookups _ _ _ _ history4 boundary_120

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary60)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary96)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary96) (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary96) (boundaryObservation boundary120)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_0 : RawSeedAt 0 := by
  change RawSeedCertificate (⟨0,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨0,by decide⟩ : ParentId) (⟨0,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary96) (boundaryObservation boundary120)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed0

namespace Seed1

private theorem seed_lookup : canonicalSeed (⟨1,by decide⟩ : ParentId)=(⟨1,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨1,by decide⟩ : ProductId)=(⟨1,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary60 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_60 : row (⟨60,by decide⟩ : BaseId)=boundary60 := rfl

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem history0 : parentHistory (⟨1,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨1,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨1,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨1,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨1,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨1,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨1,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨98,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨1,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary98 :=
  observation_of_lookups _ _ _ _ history3 boundary_98

private theorem history4 : parentHistory (⟨1,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨1,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
  observation_of_lookups _ _ _ _ history4 boundary_122

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary60)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary98) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary98) (boundaryObservation boundary122)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_1 : RawSeedAt 1 := by
  change RawSeedCertificate (⟨1,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1,by decide⟩ : ParentId) (⟨1,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary98) (boundaryObservation boundary122)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1

namespace Seed2

private theorem seed_lookup : canonicalSeed (⟨2,by decide⟩ : ParentId)=(⟨2,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨2,by decide⟩ : ProductId)=(⟨2,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary60 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_60 : row (⟨60,by decide⟩ : BaseId)=boundary60 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private theorem history0 : parentHistory (⟨2,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨2,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨2,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨2,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨2,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨2,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨2,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨2,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history3 boundary_100

private theorem history4 : parentHistory (⟨2,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨2,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history4 boundary_127

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary60)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary127)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_2 : RawSeedAt 2 := by
  change RawSeedCertificate (⟨2,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨2,by decide⟩ : ParentId) (⟨2,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary127)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed2

namespace Seed3

private theorem seed_lookup : canonicalSeed (⟨3,by decide⟩ : ParentId)=(⟨3,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨3,by decide⟩ : ProductId)=(⟨3,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary60 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_60 : row (⟨60,by decide⟩ : BaseId)=boundary60 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem history0 : parentHistory (⟨3,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨3,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨3,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨3,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨3,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨3,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨3,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨3,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history3 boundary_100

private theorem history4 : parentHistory (⟨3,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨3,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history4 boundary_128

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary60)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary128)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_3 : RawSeedAt 3 := by
  change RawSeedCertificate (⟨3,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨3,by decide⟩ : ParentId) (⟨3,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary128)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed3

namespace Seed4

private theorem seed_lookup : canonicalSeed (⟨4,by decide⟩ : ParentId)=(⟨4,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨4,by decide⟩ : ProductId)=(⟨4,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary60 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_60 : row (⟨60,by decide⟩ : BaseId)=boundary60 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private theorem history0 : parentHistory (⟨4,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨4,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨4,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨4,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨4,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨4,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨4,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨4,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history3 boundary_103

private theorem history4 : parentHistory (⟨4,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨4,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history4 boundary_133

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary60)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary133)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_4 : RawSeedAt 4 := by
  change RawSeedCertificate (⟨4,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨4,by decide⟩ : ParentId) (⟨4,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary133)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed4

namespace Seed5

private theorem seed_lookup : canonicalSeed (⟨5,by decide⟩ : ParentId)=(⟨5,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨5,by decide⟩ : ProductId)=(⟨5,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary60 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_60 : row (⟨60,by decide⟩ : BaseId)=boundary60 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem history0 : parentHistory (⟨5,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨5,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨5,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨5,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨5,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨5,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨5,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨5,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history3 boundary_103

private theorem history4 : parentHistory (⟨5,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨5,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history4 boundary_134

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary60)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary134)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_5 : RawSeedAt 5 := by
  change RawSeedCertificate (⟨5,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨5,by decide⟩ : ParentId) (⟨5,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary134)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed5

namespace Seed6

private theorem seed_lookup : canonicalSeed (⟨6,by decide⟩ : ParentId)=(⟨6,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨6,by decide⟩ : ProductId)=(⟨6,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary61 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_61 : row (⟨61,by decide⟩ : BaseId)=boundary61 := rfl

private def boundary96 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary120 : Boundary :=
  ⟨⟨4,by decide⟩,⟨10,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_120 : row (⟨120,by decide⟩ : BaseId)=boundary120 := rfl

private theorem history0 : parentHistory (⟨6,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨6,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨6,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨6,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨6,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨6,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨6,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨96,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨6,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary96 :=
  observation_of_lookups _ _ _ _ history3 boundary_96

private theorem history4 : parentHistory (⟨6,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨120,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨6,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary120 :=
  observation_of_lookups _ _ _ _ history4 boundary_120

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary61)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary96)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary96) (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary96) (boundaryObservation boundary120)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_6 : RawSeedAt 6 := by
  change RawSeedCertificate (⟨6,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨6,by decide⟩ : ParentId) (⟨6,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary96) (boundaryObservation boundary120)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed6

namespace Seed7

private theorem seed_lookup : canonicalSeed (⟨7,by decide⟩ : ParentId)=(⟨7,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨7,by decide⟩ : ProductId)=(⟨7,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary61 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_61 : row (⟨61,by decide⟩ : BaseId)=boundary61 := rfl

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private theorem history0 : parentHistory (⟨7,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨7,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨7,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨7,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨7,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨7,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨7,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨98,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨7,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary98 :=
  observation_of_lookups _ _ _ _ history3 boundary_98

private theorem history4 : parentHistory (⟨7,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨121,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨7,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary121 :=
  observation_of_lookups _ _ _ _ history4 boundary_121

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary61)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary121)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_7 : RawSeedAt 7 := by
  change RawSeedCertificate (⟨7,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨7,by decide⟩ : ParentId) (⟨7,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary121)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed7

namespace Seed8

private theorem seed_lookup : canonicalSeed (⟨8,by decide⟩ : ParentId)=(⟨8,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨8,by decide⟩ : ProductId)=(⟨8,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary61 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_61 : row (⟨61,by decide⟩ : BaseId)=boundary61 := rfl

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem history0 : parentHistory (⟨8,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨8,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨8,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨8,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨8,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨8,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨8,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨98,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨8,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary98 :=
  observation_of_lookups _ _ _ _ history3 boundary_98

private theorem history4 : parentHistory (⟨8,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨8,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
  observation_of_lookups _ _ _ _ history4 boundary_122

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary61)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary98)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary122)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_8 : RawSeedAt 8 := by
  change RawSeedCertificate (⟨8,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨8,by decide⟩ : ParentId) (⟨8,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary122)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed8

namespace Seed9

private theorem seed_lookup : canonicalSeed (⟨9,by decide⟩ : ParentId)=(⟨9,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨9,by decide⟩ : ProductId)=(⟨9,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary61 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_61 : row (⟨61,by decide⟩ : BaseId)=boundary61 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private theorem history0 : parentHistory (⟨9,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨9,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨9,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨9,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨9,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨9,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨9,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨9,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history3 boundary_100

private theorem history4 : parentHistory (⟨9,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨9,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history4 boundary_127

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary61)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary127)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_9 : RawSeedAt 9 := by
  change RawSeedCertificate (⟨9,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨9,by decide⟩ : ParentId) (⟨9,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary127)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed9

namespace Seed10

private theorem seed_lookup : canonicalSeed (⟨10,by decide⟩ : ParentId)=(⟨10,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨10,by decide⟩ : ProductId)=(⟨10,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary61 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_61 : row (⟨61,by decide⟩ : BaseId)=boundary61 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem history0 : parentHistory (⟨10,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨10,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨10,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨10,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨10,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨10,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨10,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨10,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history3 boundary_100

private theorem history4 : parentHistory (⟨10,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨10,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history4 boundary_128

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary61)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary100)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary128)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_10 : RawSeedAt 10 := by
  change RawSeedCertificate (⟨10,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨10,by decide⟩ : ParentId) (⟨10,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary128)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed10

namespace Seed11

private theorem seed_lookup : canonicalSeed (⟨11,by decide⟩ : ParentId)=(⟨11,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨11,by decide⟩ : ProductId)=(⟨11,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary61 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_61 : row (⟨61,by decide⟩ : BaseId)=boundary61 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private theorem history0 : parentHistory (⟨11,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨11,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨11,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨11,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨11,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨11,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨11,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨11,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history3 boundary_103

private theorem history4 : parentHistory (⟨11,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨11,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history4 boundary_133

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary61)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary133)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_11 : RawSeedAt 11 := by
  change RawSeedCertificate (⟨11,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨11,by decide⟩ : ParentId) (⟨11,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary133)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed11

namespace Seed12

private theorem seed_lookup : canonicalSeed (⟨12,by decide⟩ : ParentId)=(⟨12,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨12,by decide⟩ : ProductId)=(⟨12,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private def boundary61 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_61 : row (⟨61,by decide⟩ : BaseId)=boundary61 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem history0 : parentHistory (⟨12,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨12,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨12,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨12,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨12,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨12,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨12,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨12,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history3 boundary_103

private theorem history4 : parentHistory (⟨12,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨12,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history4 boundary_134

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary61)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary103)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary134)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_12 : RawSeedAt 12 := by
  change RawSeedCertificate (⟨12,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨12,by decide⟩ : ParentId) (⟨12,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary134)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed12

namespace Seed13

private theorem seed_lookup : canonicalSeed (⟨13,by decide⟩ : ParentId)=(⟨13,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨13,by decide⟩ : ProductId)=(⟨13,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary43 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_43 : row (⟨43,by decide⟩ : BaseId)=boundary43 := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary97 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_97 : row (⟨97,by decide⟩ : BaseId)=boundary97 := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private theorem history0 : parentHistory (⟨13,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨13,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨13,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨13,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨13,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨13,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨13,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨97,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨13,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary97 :=
  observation_of_lookups _ _ _ _ history3 boundary_97

private theorem history4 : parentHistory (⟨13,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨121,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨13,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary121 :=
  observation_of_lookups _ _ _ _ history4 boundary_121

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary43)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary72)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary97)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_13 : RawSeedAt 13 := by
  change RawSeedCertificate (⟨13,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨13,by decide⟩ : ParentId) (⟨13,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed13

namespace Seed14

private theorem seed_lookup : canonicalSeed (⟨14,by decide⟩ : ParentId)=(⟨14,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨14,by decide⟩ : ProductId)=(⟨14,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary43 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_43 : row (⟨43,by decide⟩ : BaseId)=boundary43 := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary97 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_97 : row (⟨97,by decide⟩ : BaseId)=boundary97 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem history0 : parentHistory (⟨14,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨14,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨14,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨14,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨14,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨14,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨14,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨97,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨14,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary97 :=
  observation_of_lookups _ _ _ _ history3 boundary_97

private theorem history4 : parentHistory (⟨14,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨14,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
  observation_of_lookups _ _ _ _ history4 boundary_122

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary43)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary72)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary97)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_14 : RawSeedAt 14 := by
  change RawSeedCertificate (⟨14,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨14,by decide⟩ : ParentId) (⟨14,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed14

namespace Seed15

private theorem seed_lookup : canonicalSeed (⟨15,by decide⟩ : ParentId)=(⟨15,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨15,by decide⟩ : ProductId)=(⟨15,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private def boundary43 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_43 : row (⟨43,by decide⟩ : BaseId)=boundary43 := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private theorem history0 : parentHistory (⟨15,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨15,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨15,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨15,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨15,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨15,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨15,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨15,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history3 boundary_101

private theorem history4 : parentHistory (⟨15,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨15,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history4 boundary_127

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary43)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary72)=(⟨196,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨196,by decide⟩ : PackedState)
      (boundaryObservation boundary101)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_15 : RawSeedAt 15 := by
  change RawSeedCertificate (⟨15,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨15,by decide⟩ : ParentId) (⟨15,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed15

theorem certified : SeedBlock 0 := by
  change ∀ i : Fin 16, RawSeedAt (0+i.val)
  exact Fin.cases (Seed0.seed_at_0)
    (Fin.cases (Seed1.seed_at_1)
    (Fin.cases (Seed2.seed_at_2)
    (Fin.cases (Seed3.seed_at_3)
    (Fin.cases (Seed4.seed_at_4)
    (Fin.cases (Seed5.seed_at_5)
    (Fin.cases (Seed6.seed_at_6)
    (Fin.cases (Seed7.seed_at_7)
    (Fin.cases (Seed8.seed_at_8)
    (Fin.cases (Seed9.seed_at_9)
    (Fin.cases (Seed10.seed_at_10)
    (Fin.cases (Seed11.seed_at_11)
    (Fin.cases (Seed12.seed_at_12)
    (Fin.cases (Seed13.seed_at_13)
    (Fin.cases (Seed14.seed_at_14)
    (Fin.cases (Seed15.seed_at_15)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block000.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block000

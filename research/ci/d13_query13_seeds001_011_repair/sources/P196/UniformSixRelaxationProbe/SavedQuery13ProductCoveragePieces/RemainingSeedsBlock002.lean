import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedStepComposition

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block002

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed32

private theorem seed_lookup : canonicalSeed (⟨32,by decide⟩ : ParentId)=(⟨32,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨32,by decide⟩ : ProductId)=(⟨32,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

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

private theorem history0 : parentHistory (⟨32,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨32,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨32,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨32,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨32,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨32,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨32,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨32,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history3 boundary_103

private theorem history4 : parentHistory (⟨32,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨32,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history4 boundary_134

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary134)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_32 : RawSeedAt 32 := by
  change RawSeedCertificate (⟨32,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨32,by decide⟩ : ParentId) (⟨32,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary134)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed32

namespace Seed33

private theorem seed_lookup : canonicalSeed (⟨33,by decide⟩ : ParentId)=(⟨33,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨33,by decide⟩ : ProductId)=(⟨33,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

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

private theorem history0 : parentHistory (⟨33,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨33,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨33,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨33,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨33,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨33,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨33,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨96,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨33,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary96 :=
  observation_of_lookups _ _ _ _ history3 boundary_96

private theorem history4 : parentHistory (⟨33,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨120,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨33,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary120 :=
  observation_of_lookups _ _ _ _ history4 boundary_120

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary96) (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary96) (boundaryObservation boundary120)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_33 : RawSeedAt 33 := by
  change RawSeedCertificate (⟨33,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨33,by decide⟩ : ParentId) (⟨33,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary96) (boundaryObservation boundary120)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed33

namespace Seed34

private theorem seed_lookup : canonicalSeed (⟨34,by decide⟩ : ParentId)=(⟨34,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨34,by decide⟩ : ProductId)=(⟨34,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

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

private theorem history0 : parentHistory (⟨34,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨34,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨34,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨34,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨34,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨34,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨34,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨98,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨34,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary98 :=
  observation_of_lookups _ _ _ _ history3 boundary_98

private theorem history4 : parentHistory (⟨34,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨121,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨34,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary121 :=
  observation_of_lookups _ _ _ _ history4 boundary_121

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary121)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_34 : RawSeedAt 34 := by
  change RawSeedCertificate (⟨34,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨34,by decide⟩ : ParentId) (⟨34,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary121)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed34

namespace Seed35

private theorem seed_lookup : canonicalSeed (⟨35,by decide⟩ : ParentId)=(⟨35,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨35,by decide⟩ : ProductId)=(⟨35,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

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

private theorem history0 : parentHistory (⟨35,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨35,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨35,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨35,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨35,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨35,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨35,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨98,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨35,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary98 :=
  observation_of_lookups _ _ _ _ history3 boundary_98

private theorem history4 : parentHistory (⟨35,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨35,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
  observation_of_lookups _ _ _ _ history4 boundary_122

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary122)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_35 : RawSeedAt 35 := by
  change RawSeedCertificate (⟨35,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨35,by decide⟩ : ParentId) (⟨35,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary122)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed35

namespace Seed36

private theorem seed_lookup : canonicalSeed (⟨36,by decide⟩ : ParentId)=(⟨36,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨36,by decide⟩ : ProductId)=(⟨36,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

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

private theorem history0 : parentHistory (⟨36,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨36,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨36,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨36,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨36,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨36,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨36,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨36,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history3 boundary_100

private theorem history4 : parentHistory (⟨36,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨36,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history4 boundary_127

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary127)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_36 : RawSeedAt 36 := by
  change RawSeedCertificate (⟨36,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨36,by decide⟩ : ParentId) (⟨36,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary127)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed36

namespace Seed37

private theorem seed_lookup : canonicalSeed (⟨37,by decide⟩ : ParentId)=(⟨37,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨37,by decide⟩ : ProductId)=(⟨37,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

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

private theorem history0 : parentHistory (⟨37,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨37,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨37,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨37,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨37,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨37,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨37,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨37,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history3 boundary_100

private theorem history4 : parentHistory (⟨37,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨37,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history4 boundary_128

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary128)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_37 : RawSeedAt 37 := by
  change RawSeedCertificate (⟨37,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨37,by decide⟩ : ParentId) (⟨37,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary128)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed37

namespace Seed38

private theorem seed_lookup : canonicalSeed (⟨38,by decide⟩ : ParentId)=(⟨38,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨38,by decide⟩ : ProductId)=(⟨38,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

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

private theorem history0 : parentHistory (⟨38,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨38,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨38,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨38,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨38,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨38,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨38,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨38,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history3 boundary_103

private theorem history4 : parentHistory (⟨38,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨38,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history4 boundary_133

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary133)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_38 : RawSeedAt 38 := by
  change RawSeedCertificate (⟨38,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨38,by decide⟩ : ParentId) (⟨38,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary133)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed38

namespace Seed39

private theorem seed_lookup : canonicalSeed (⟨39,by decide⟩ : ParentId)=(⟨39,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨39,by decide⟩ : ProductId)=(⟨39,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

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

private theorem history0 : parentHistory (⟨39,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨39,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨39,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨39,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨39,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨39,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨39,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨39,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history3 boundary_103

private theorem history4 : parentHistory (⟨39,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨39,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history4 boundary_134

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary134)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_39 : RawSeedAt 39 := by
  change RawSeedCertificate (⟨39,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨39,by decide⟩ : ParentId) (⟨39,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary134)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed39

namespace Seed40

private theorem seed_lookup : canonicalSeed (⟨40,by decide⟩ : ParentId)=(⟨40,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨40,by decide⟩ : ProductId)=(⟨40,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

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

private theorem history0 : parentHistory (⟨40,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨40,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨40,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨40,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨40,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨40,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨40,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨97,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨40,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary97 :=
  observation_of_lookups _ _ _ _ history3 boundary_97

private theorem history4 : parentHistory (⟨40,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨121,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨40,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary121 :=
  observation_of_lookups _ _ _ _ history4 boundary_121

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_40 : RawSeedAt 40 := by
  change RawSeedCertificate (⟨40,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨40,by decide⟩ : ParentId) (⟨40,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed40

namespace Seed41

private theorem seed_lookup : canonicalSeed (⟨41,by decide⟩ : ParentId)=(⟨41,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨41,by decide⟩ : ProductId)=(⟨41,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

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

private theorem history0 : parentHistory (⟨41,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨41,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨41,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨41,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨41,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨41,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨41,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨97,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨41,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary97 :=
  observation_of_lookups _ _ _ _ history3 boundary_97

private theorem history4 : parentHistory (⟨41,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨41,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
  observation_of_lookups _ _ _ _ history4 boundary_122

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_41 : RawSeedAt 41 := by
  change RawSeedCertificate (⟨41,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨41,by decide⟩ : ParentId) (⟨41,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed41

namespace Seed42

private theorem seed_lookup : canonicalSeed (⟨42,by decide⟩ : ParentId)=(⟨42,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨42,by decide⟩ : ProductId)=(⟨42,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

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

private theorem history0 : parentHistory (⟨42,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨42,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨42,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨42,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨42,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨42,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨42,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨42,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history3 boundary_101

private theorem history4 : parentHistory (⟨42,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨42,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history4 boundary_127

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_42 : RawSeedAt 42 := by
  change RawSeedCertificate (⟨42,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨42,by decide⟩ : ParentId) (⟨42,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed42

namespace Seed43

private theorem seed_lookup : canonicalSeed (⟨43,by decide⟩ : ParentId)=(⟨43,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨43,by decide⟩ : ProductId)=(⟨43,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

private def boundary43 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_43 : row (⟨43,by decide⟩ : BaseId)=boundary43 := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem history0 : parentHistory (⟨43,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨43,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨43,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨43,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨43,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨43,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨43,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨43,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history3 boundary_101

private theorem history4 : parentHistory (⟨43,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨43,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history4 boundary_128

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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
      (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_43 : RawSeedAt 43 := by
  change RawSeedCertificate (⟨43,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨43,by decide⟩ : ParentId) (⟨43,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed43

namespace Seed44

private theorem seed_lookup : canonicalSeed (⟨44,by decide⟩ : ParentId)=(⟨44,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨44,by decide⟩ : ProductId)=(⟨44,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

private def boundary43 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_43 : row (⟨43,by decide⟩ : BaseId)=boundary43 := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private theorem history0 : parentHistory (⟨44,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨44,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨44,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨44,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨44,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨44,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨44,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨44,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history3 boundary_104

private theorem history4 : parentHistory (⟨44,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨44,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history4 boundary_133

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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
      (boundaryObservation boundary104)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_44 : RawSeedAt 44 := by
  change RawSeedCertificate (⟨44,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨44,by decide⟩ : ParentId) (⟨44,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed44

namespace Seed45

private theorem seed_lookup : canonicalSeed (⟨45,by decide⟩ : ParentId)=(⟨45,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨45,by decide⟩ : ProductId)=(⟨45,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

private def boundary43 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_43 : row (⟨43,by decide⟩ : BaseId)=boundary43 := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem history0 : parentHistory (⟨45,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨45,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨45,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨45,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨45,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨45,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨45,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨45,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history3 boundary_104

private theorem history4 : parentHistory (⟨45,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨45,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history4 boundary_134

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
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
      (boundaryObservation boundary104)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_45 : RawSeedAt 45 := by
  change RawSeedCertificate (⟨45,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨45,by decide⟩ : ParentId) (⟨45,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed45

namespace Seed46

private theorem seed_lookup : canonicalSeed (⟨46,by decide⟩ : ParentId)=(⟨46,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨46,by decide⟩ : ProductId)=(⟨46,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary3 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_3 : row (⟨3,by decide⟩ : BaseId)=boundary3 := rfl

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

private theorem history0 : parentHistory (⟨46,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨3,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨46,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary3 :=
  observation_of_lookups _ _ _ _ history0 boundary_3

private theorem history1 : parentHistory (⟨46,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨46,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨46,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨46,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨46,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨97,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨46,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary97 :=
  observation_of_lookups _ _ _ _ history3 boundary_97

private theorem history4 : parentHistory (⟨46,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨121,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨46,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary121 :=
  observation_of_lookups _ _ _ _ history4 boundary_121

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary3)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary3) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary3) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_46 : RawSeedAt 46 := by
  change RawSeedCertificate (⟨46,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨46,by decide⟩ : ParentId) (⟨46,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary3) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed46

namespace Seed47

private theorem seed_lookup : canonicalSeed (⟨47,by decide⟩ : ParentId)=(⟨47,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨47,by decide⟩ : ProductId)=(⟨47,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary3 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_3 : row (⟨3,by decide⟩ : BaseId)=boundary3 := rfl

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

private theorem history0 : parentHistory (⟨47,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨3,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨47,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary3 :=
  observation_of_lookups _ _ _ _ history0 boundary_3

private theorem history1 : parentHistory (⟨47,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨47,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨47,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨47,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨47,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨97,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨47,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary97 :=
  observation_of_lookups _ _ _ _ history3 boundary_97

private theorem history4 : parentHistory (⟨47,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨47,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
  observation_of_lookups _ _ _ _ history4 boundary_122

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary3)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary3) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary3) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_47 : RawSeedAt 47 := by
  change RawSeedCertificate (⟨47,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨47,by decide⟩ : ParentId) (⟨47,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary3) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed47

theorem certified : SeedBlock 2 := by
  change ∀ i : Fin 16, RawSeedAt (32+i.val)
  exact Fin.cases (Seed32.seed_at_32)
    (Fin.cases (Seed33.seed_at_33)
    (Fin.cases (Seed34.seed_at_34)
    (Fin.cases (Seed35.seed_at_35)
    (Fin.cases (Seed36.seed_at_36)
    (Fin.cases (Seed37.seed_at_37)
    (Fin.cases (Seed38.seed_at_38)
    (Fin.cases (Seed39.seed_at_39)
    (Fin.cases (Seed40.seed_at_40)
    (Fin.cases (Seed41.seed_at_41)
    (Fin.cases (Seed42.seed_at_42)
    (Fin.cases (Seed43.seed_at_43)
    (Fin.cases (Seed44.seed_at_44)
    (Fin.cases (Seed45.seed_at_45)
    (Fin.cases (Seed46.seed_at_46)
    (Fin.cases (Seed47.seed_at_47)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block002.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block002

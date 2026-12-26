import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedStepComposition

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block021

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed336

private theorem seed_lookup : canonicalSeed (⟨336,by decide⟩ : ParentId)=(⟨336,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨336,by decide⟩ : ProductId)=(⟨336,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨336,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨336,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨336,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨336,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨336,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨336,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨336,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨336,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history3 boundary_100

private theorem history4 : parentHistory (⟨336,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨336,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history4 boundary_127

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary127)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_336 : RawSeedAt 336 := by
  change RawSeedCertificate (⟨336,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨336,by decide⟩ : ParentId) (⟨336,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary127)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed336

namespace Seed337

private theorem seed_lookup : canonicalSeed (⟨337,by decide⟩ : ParentId)=(⟨337,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨337,by decide⟩ : ProductId)=(⟨337,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨337,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨337,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨337,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨337,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨337,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨337,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨337,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨337,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history3 boundary_100

private theorem history4 : parentHistory (⟨337,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨337,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history4 boundary_128

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary128)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_337 : RawSeedAt 337 := by
  change RawSeedCertificate (⟨337,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨337,by decide⟩ : ParentId) (⟨337,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary100) (boundaryObservation boundary128)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed337

namespace Seed338

private theorem seed_lookup : canonicalSeed (⟨338,by decide⟩ : ParentId)=(⟨338,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨338,by decide⟩ : ProductId)=(⟨338,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨338,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨338,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨338,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨338,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨338,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨338,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨338,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨338,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history3 boundary_103

private theorem history4 : parentHistory (⟨338,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨338,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history4 boundary_133

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary133)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_338 : RawSeedAt 338 := by
  change RawSeedCertificate (⟨338,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨338,by decide⟩ : ParentId) (⟨338,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary133)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed338

namespace Seed339

private theorem seed_lookup : canonicalSeed (⟨339,by decide⟩ : ParentId)=(⟨339,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨339,by decide⟩ : ProductId)=(⟨339,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨339,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨339,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨339,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨339,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨339,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨339,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨339,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨339,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history3 boundary_103

private theorem history4 : parentHistory (⟨339,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨339,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history4 boundary_134

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary134)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_339 : RawSeedAt 339 := by
  change RawSeedCertificate (⟨339,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨339,by decide⟩ : ParentId) (⟨339,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary103) (boundaryObservation boundary134)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed339

namespace Seed340

private theorem seed_lookup : canonicalSeed (⟨340,by decide⟩ : ParentId)=(⟨340,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨340,by decide⟩ : ProductId)=(⟨340,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨340,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨340,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨340,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨340,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨340,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨340,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨340,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨97,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨340,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary97 :=
  observation_of_lookups _ _ _ _ history3 boundary_97

private theorem history4 : parentHistory (⟨340,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨121,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨340,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary121 :=
  observation_of_lookups _ _ _ _ history4 boundary_121

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_340 : RawSeedAt 340 := by
  change RawSeedCertificate (⟨340,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨340,by decide⟩ : ParentId) (⟨340,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed340

namespace Seed341

private theorem seed_lookup : canonicalSeed (⟨341,by decide⟩ : ParentId)=(⟨341,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨341,by decide⟩ : ProductId)=(⟨341,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨341,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨341,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨341,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨341,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨341,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨341,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨341,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨97,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨341,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary97 :=
  observation_of_lookups _ _ _ _ history3 boundary_97

private theorem history4 : parentHistory (⟨341,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨341,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
  observation_of_lookups _ _ _ _ history4 boundary_122

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_341 : RawSeedAt 341 := by
  change RawSeedCertificate (⟨341,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨341,by decide⟩ : ParentId) (⟨341,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed341

namespace Seed342

private theorem seed_lookup : canonicalSeed (⟨342,by decide⟩ : ParentId)=(⟨342,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨342,by decide⟩ : ProductId)=(⟨342,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨342,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨342,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨342,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨342,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨342,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨342,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨342,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨342,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history3 boundary_101

private theorem history4 : parentHistory (⟨342,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨342,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history4 boundary_127

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_342 : RawSeedAt 342 := by
  change RawSeedCertificate (⟨342,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨342,by decide⟩ : ParentId) (⟨342,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed342

namespace Seed343

private theorem seed_lookup : canonicalSeed (⟨343,by decide⟩ : ParentId)=(⟨343,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨343,by decide⟩ : ProductId)=(⟨343,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨343,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨343,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨343,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨343,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨343,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨343,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨343,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨343,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history3 boundary_101

private theorem history4 : parentHistory (⟨343,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨343,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history4 boundary_128

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_343 : RawSeedAt 343 := by
  change RawSeedCertificate (⟨343,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨343,by decide⟩ : ParentId) (⟨343,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed343

namespace Seed344

private theorem seed_lookup : canonicalSeed (⟨344,by decide⟩ : ParentId)=(⟨344,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨344,by decide⟩ : ProductId)=(⟨344,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨344,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨344,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨344,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨344,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨344,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨344,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨344,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨344,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history3 boundary_104

private theorem history4 : parentHistory (⟨344,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨344,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history4 boundary_133

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_344 : RawSeedAt 344 := by
  change RawSeedCertificate (⟨344,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨344,by decide⟩ : ParentId) (⟨344,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed344

namespace Seed345

private theorem seed_lookup : canonicalSeed (⟨345,by decide⟩ : ParentId)=(⟨345,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨345,by decide⟩ : ProductId)=(⟨345,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨345,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨345,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨345,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨345,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨345,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨345,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨345,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨345,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history3 boundary_104

private theorem history4 : parentHistory (⟨345,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨345,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history4 boundary_134

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_345 : RawSeedAt 345 := by
  change RawSeedCertificate (⟨345,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨345,by decide⟩ : ParentId) (⟨345,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed345

namespace Seed346

private theorem seed_lookup : canonicalSeed (⟨346,by decide⟩ : ParentId)=(⟨346,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨346,by decide⟩ : ProductId)=(⟨346,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

private def boundary48 : Boundary :=
  ⟨⟨1,by decide⟩,⟨7,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_48 : row (⟨48,by decide⟩ : BaseId)=boundary48 := rfl

private def boundary86 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_86 : row (⟨86,by decide⟩ : BaseId)=boundary86 := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private theorem history0 : parentHistory (⟨346,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨346,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨346,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨48,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨346,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary48 :=
  observation_of_lookups _ _ _ _ history1 boundary_48

private theorem history2 : parentHistory (⟨346,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨346,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history2 boundary_86

private theorem history3 : parentHistory (⟨346,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨346,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history3 boundary_104

private theorem history4 : parentHistory (⟨346,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨346,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history4 boundary_133

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary48)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary86)=(⟨196,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary48) (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary48) (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary133)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_346 : RawSeedAt 346 := by
  change RawSeedCertificate (⟨346,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨346,by decide⟩ : ParentId) (⟨346,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary48) (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary133)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed346

namespace Seed347

private theorem seed_lookup : canonicalSeed (⟨347,by decide⟩ : ParentId)=(⟨347,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨347,by decide⟩ : ProductId)=(⟨347,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

private def boundary48 : Boundary :=
  ⟨⟨1,by decide⟩,⟨7,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_48 : row (⟨48,by decide⟩ : BaseId)=boundary48 := rfl

private def boundary86 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_86 : row (⟨86,by decide⟩ : BaseId)=boundary86 := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem history0 : parentHistory (⟨347,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨347,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨347,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨48,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨347,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary48 :=
  observation_of_lookups _ _ _ _ history1 boundary_48

private theorem history2 : parentHistory (⟨347,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨347,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history2 boundary_86

private theorem history3 : parentHistory (⟨347,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨347,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history3 boundary_104

private theorem history4 : parentHistory (⟨347,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨347,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history4 boundary_134

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary48)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary86)=(⟨196,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary48) (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary48) (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary134)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_347 : RawSeedAt 347 := by
  change RawSeedCertificate (⟨347,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨347,by decide⟩ : ParentId) (⟨347,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary48) (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary134)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed347

namespace Seed348

private theorem seed_lookup : canonicalSeed (⟨348,by decide⟩ : ParentId)=(⟨348,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨348,by decide⟩ : ProductId)=(⟨348,by decide⟩,⟨42,by decide⟩) := by
  decide +kernel

private def boundary21 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_21 : row (⟨21,by decide⟩ : BaseId)=boundary21 := rfl

private def boundary44 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_44 : row (⟨44,by decide⟩ : BaseId)=boundary44 := rfl

private def boundary68 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_68 : row (⟨68,by decide⟩ : BaseId)=boundary68 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private theorem history0 : parentHistory (⟨348,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨21,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨348,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary21 :=
  observation_of_lookups _ _ _ _ history0 boundary_21

private theorem history1 : parentHistory (⟨348,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨44,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨348,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary44 :=
  observation_of_lookups _ _ _ _ history1 boundary_44

private theorem history2 : parentHistory (⟨348,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨68,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨348,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary68 :=
  observation_of_lookups _ _ _ _ history2 boundary_68

private theorem history3 : parentHistory (⟨348,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨348,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history3 boundary_95

private theorem history4 : parentHistory (⟨348,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨348,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history4 boundary_119

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary21)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary44)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary68)=(⟨210,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary95)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary21) (boundaryObservation boundary44) (boundaryObservation boundary68) (boundaryObservation boundary95) (boundaryObservation boundary119)=(⟨42,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary21) (boundaryObservation boundary44) (boundaryObservation boundary68) (boundaryObservation boundary95) (boundaryObservation boundary119)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_348 : RawSeedAt 348 := by
  change RawSeedCertificate (⟨348,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨348,by decide⟩ : ParentId) (⟨348,by decide⟩ : ProductId) (⟨42,by decide⟩ : PackedState)
    (boundaryObservation boundary21) (boundaryObservation boundary44) (boundaryObservation boundary68) (boundaryObservation boundary95) (boundaryObservation boundary119)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed348

namespace Seed349

private theorem seed_lookup : canonicalSeed (⟨349,by decide⟩ : ParentId)=(⟨349,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨349,by decide⟩ : ProductId)=(⟨349,by decide⟩,⟨42,by decide⟩) := by
  decide +kernel

private def boundary21 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_21 : row (⟨21,by decide⟩ : BaseId)=boundary21 := rfl

private def boundary44 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_44 : row (⟨44,by decide⟩ : BaseId)=boundary44 := rfl

private def boundary68 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_68 : row (⟨68,by decide⟩ : BaseId)=boundary68 := rfl

private def boundary99 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private theorem history0 : parentHistory (⟨349,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨21,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨349,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary21 :=
  observation_of_lookups _ _ _ _ history0 boundary_21

private theorem history1 : parentHistory (⟨349,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨44,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨349,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary44 :=
  observation_of_lookups _ _ _ _ history1 boundary_44

private theorem history2 : parentHistory (⟨349,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨68,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨349,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary68 :=
  observation_of_lookups _ _ _ _ history2 boundary_68

private theorem history3 : parentHistory (⟨349,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨99,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨349,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary99 :=
  observation_of_lookups _ _ _ _ history3 boundary_99

private theorem history4 : parentHistory (⟨349,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨123,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨349,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary123 :=
  observation_of_lookups _ _ _ _ history4 boundary_123

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary21)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary44)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary68)=(⟨210,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary99)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary123)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary21) (boundaryObservation boundary44) (boundaryObservation boundary68) (boundaryObservation boundary99) (boundaryObservation boundary123)=(⟨42,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary21) (boundaryObservation boundary44) (boundaryObservation boundary68) (boundaryObservation boundary99) (boundaryObservation boundary123)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_349 : RawSeedAt 349 := by
  change RawSeedCertificate (⟨349,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨349,by decide⟩ : ParentId) (⟨349,by decide⟩ : ProductId) (⟨42,by decide⟩ : PackedState)
    (boundaryObservation boundary21) (boundaryObservation boundary44) (boundaryObservation boundary68) (boundaryObservation boundary99) (boundaryObservation boundary123)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed349

namespace Seed350

private theorem seed_lookup : canonicalSeed (⟨350,by decide⟩ : ParentId)=(⟨350,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨350,by decide⟩ : ProductId)=(⟨350,by decide⟩,⟨42,by decide⟩) := by
  decide +kernel

private def boundary21 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_21 : row (⟨21,by decide⟩ : BaseId)=boundary21 := rfl

private def boundary44 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_44 : row (⟨44,by decide⟩ : BaseId)=boundary44 := rfl

private def boundary68 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_68 : row (⟨68,by decide⟩ : BaseId)=boundary68 := rfl

private def boundary99 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary124 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_124 : row (⟨124,by decide⟩ : BaseId)=boundary124 := rfl

private theorem history0 : parentHistory (⟨350,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨21,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨350,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary21 :=
  observation_of_lookups _ _ _ _ history0 boundary_21

private theorem history1 : parentHistory (⟨350,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨44,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨350,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary44 :=
  observation_of_lookups _ _ _ _ history1 boundary_44

private theorem history2 : parentHistory (⟨350,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨68,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨350,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary68 :=
  observation_of_lookups _ _ _ _ history2 boundary_68

private theorem history3 : parentHistory (⟨350,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨99,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨350,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary99 :=
  observation_of_lookups _ _ _ _ history3 boundary_99

private theorem history4 : parentHistory (⟨350,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨124,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨350,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary124 :=
  observation_of_lookups _ _ _ _ history4 boundary_124

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary21)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary44)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary68)=(⟨210,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary99)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary124)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary21) (boundaryObservation boundary44) (boundaryObservation boundary68) (boundaryObservation boundary99) (boundaryObservation boundary124)=(⟨42,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary21) (boundaryObservation boundary44) (boundaryObservation boundary68) (boundaryObservation boundary99) (boundaryObservation boundary124)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_350 : RawSeedAt 350 := by
  change RawSeedCertificate (⟨350,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨350,by decide⟩ : ParentId) (⟨350,by decide⟩ : ProductId) (⟨42,by decide⟩ : PackedState)
    (boundaryObservation boundary21) (boundaryObservation boundary44) (boundaryObservation boundary68) (boundaryObservation boundary99) (boundaryObservation boundary124)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed350

namespace Seed351

private theorem seed_lookup : canonicalSeed (⟨351,by decide⟩ : ParentId)=(⟨351,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨351,by decide⟩ : ProductId)=(⟨351,by decide⟩,⟨42,by decide⟩) := by
  decide +kernel

private def boundary21 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_21 : row (⟨21,by decide⟩ : BaseId)=boundary21 := rfl

private def boundary44 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_44 : row (⟨44,by decide⟩ : BaseId)=boundary44 := rfl

private def boundary68 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_68 : row (⟨68,by decide⟩ : BaseId)=boundary68 := rfl

private def boundary102 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private theorem history0 : parentHistory (⟨351,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨21,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨351,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary21 :=
  observation_of_lookups _ _ _ _ history0 boundary_21

private theorem history1 : parentHistory (⟨351,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨44,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨351,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary44 :=
  observation_of_lookups _ _ _ _ history1 boundary_44

private theorem history2 : parentHistory (⟨351,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨68,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨351,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary68 :=
  observation_of_lookups _ _ _ _ history2 boundary_68

private theorem history3 : parentHistory (⟨351,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨351,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history3 boundary_102

private theorem history4 : parentHistory (⟨351,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨129,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨351,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary129 :=
  observation_of_lookups _ _ _ _ history4 boundary_129

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary21)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary44)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary68)=(⟨210,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨210,by decide⟩ : PackedState)
      (boundaryObservation boundary102)=(⟨28,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨28,by decide⟩ : PackedState)
      (boundaryObservation boundary129)=(⟨42,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary21) (boundaryObservation boundary44) (boundaryObservation boundary68) (boundaryObservation boundary102) (boundaryObservation boundary129)=(⟨42,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary21) (boundaryObservation boundary44) (boundaryObservation boundary68) (boundaryObservation boundary102) (boundaryObservation boundary129)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨210,by decide⟩ : PackedState) (⟨28,by decide⟩ : PackedState) (⟨42,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_351 : RawSeedAt 351 := by
  change RawSeedCertificate (⟨351,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨351,by decide⟩ : ParentId) (⟨351,by decide⟩ : ProductId) (⟨42,by decide⟩ : PackedState)
    (boundaryObservation boundary21) (boundaryObservation boundary44) (boundaryObservation boundary68) (boundaryObservation boundary102) (boundaryObservation boundary129)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed351

theorem certified : SeedBlock 21 := by
  change ∀ i : Fin 16, RawSeedAt (336+i.val)
  exact Fin.cases (Seed336.seed_at_336)
    (Fin.cases (Seed337.seed_at_337)
    (Fin.cases (Seed338.seed_at_338)
    (Fin.cases (Seed339.seed_at_339)
    (Fin.cases (Seed340.seed_at_340)
    (Fin.cases (Seed341.seed_at_341)
    (Fin.cases (Seed342.seed_at_342)
    (Fin.cases (Seed343.seed_at_343)
    (Fin.cases (Seed344.seed_at_344)
    (Fin.cases (Seed345.seed_at_345)
    (Fin.cases (Seed346.seed_at_346)
    (Fin.cases (Seed347.seed_at_347)
    (Fin.cases (Seed348.seed_at_348)
    (Fin.cases (Seed349.seed_at_349)
    (Fin.cases (Seed350.seed_at_350)
    (Fin.cases (Seed351.seed_at_351)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block021.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block021

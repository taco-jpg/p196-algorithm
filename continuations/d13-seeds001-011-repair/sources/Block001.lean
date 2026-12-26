import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedStepComposition

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block001

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed16

private theorem seed_lookup : canonicalSeed (⟨16,by decide⟩ : ParentId)=(⟨16,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨16,by decide⟩ : ProductId)=(⟨16,by decide⟩,⟨588,by decide⟩) := by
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

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem history0 : parentHistory (⟨16,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨16,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨16,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨16,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨16,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨16,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨16,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨16,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history3 boundary_101

private theorem history4 : parentHistory (⟨16,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨16,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_16 : RawSeedAt 16 := by
  change RawSeedCertificate (⟨16,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨16,by decide⟩ : ParentId) (⟨16,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed16

namespace Seed17

private theorem seed_lookup : canonicalSeed (⟨17,by decide⟩ : ParentId)=(⟨17,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨17,by decide⟩ : ProductId)=(⟨17,by decide⟩,⟨588,by decide⟩) := by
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

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private theorem history0 : parentHistory (⟨17,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨17,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨17,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨17,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨17,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨17,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨17,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨17,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history3 boundary_104

private theorem history4 : parentHistory (⟨17,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨17,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_17 : RawSeedAt 17 := by
  change RawSeedCertificate (⟨17,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨17,by decide⟩ : ParentId) (⟨17,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed17

namespace Seed18

private theorem seed_lookup : canonicalSeed (⟨18,by decide⟩ : ParentId)=(⟨18,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨18,by decide⟩ : ProductId)=(⟨18,by decide⟩,⟨588,by decide⟩) := by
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

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private theorem history0 : parentHistory (⟨18,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨18,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history0 boundary_0

private theorem history1 : parentHistory (⟨18,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨18,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨18,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨18,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨18,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨18,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history3 boundary_104

private theorem history4 : parentHistory (⟨18,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨18,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_18 : RawSeedAt 18 := by
  change RawSeedCertificate (⟨18,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨18,by decide⟩ : ParentId) (⟨18,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary0) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed18

namespace Seed19

private theorem seed_lookup : canonicalSeed (⟨19,by decide⟩ : ParentId)=(⟨19,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨19,by decide⟩ : ProductId)=(⟨19,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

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

private theorem history0 : parentHistory (⟨19,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨1,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨19,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary1 :=
  observation_of_lookups _ _ _ _ history0 boundary_1

private theorem history1 : parentHistory (⟨19,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨19,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨19,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨19,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨19,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨97,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨19,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary97 :=
  observation_of_lookups _ _ _ _ history3 boundary_97

private theorem history4 : parentHistory (⟨19,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨121,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨19,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary121 :=
  observation_of_lookups _ _ _ _ history4 boundary_121

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_19 : RawSeedAt 19 := by
  change RawSeedCertificate (⟨19,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨19,by decide⟩ : ParentId) (⟨19,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary121)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed19

namespace Seed20

private theorem seed_lookup : canonicalSeed (⟨20,by decide⟩ : ParentId)=(⟨20,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨20,by decide⟩ : ProductId)=(⟨20,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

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

private theorem history0 : parentHistory (⟨20,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨1,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨20,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary1 :=
  observation_of_lookups _ _ _ _ history0 boundary_1

private theorem history1 : parentHistory (⟨20,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨20,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨20,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨20,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨20,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨97,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨20,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary97 :=
  observation_of_lookups _ _ _ _ history3 boundary_97

private theorem history4 : parentHistory (⟨20,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨20,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
  observation_of_lookups _ _ _ _ history4 boundary_122

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_20 : RawSeedAt 20 := by
  change RawSeedCertificate (⟨20,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨20,by decide⟩ : ParentId) (⟨20,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary97) (boundaryObservation boundary122)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed20

namespace Seed21

private theorem seed_lookup : canonicalSeed (⟨21,by decide⟩ : ParentId)=(⟨21,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨21,by decide⟩ : ProductId)=(⟨21,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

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

private theorem history0 : parentHistory (⟨21,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨1,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨21,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary1 :=
  observation_of_lookups _ _ _ _ history0 boundary_1

private theorem history1 : parentHistory (⟨21,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨21,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨21,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨21,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨21,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨21,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history3 boundary_101

private theorem history4 : parentHistory (⟨21,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨21,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history4 boundary_127

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_21 : RawSeedAt 21 := by
  change RawSeedCertificate (⟨21,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨21,by decide⟩ : ParentId) (⟨21,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed21

namespace Seed22

private theorem seed_lookup : canonicalSeed (⟨22,by decide⟩ : ParentId)=(⟨22,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨22,by decide⟩ : ProductId)=(⟨22,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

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

private theorem history0 : parentHistory (⟨22,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨1,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨22,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary1 :=
  observation_of_lookups _ _ _ _ history0 boundary_1

private theorem history1 : parentHistory (⟨22,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨22,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨22,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨22,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨22,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨22,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history3 boundary_101

private theorem history4 : parentHistory (⟨22,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨22,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history4 boundary_128

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_22 : RawSeedAt 22 := by
  change RawSeedCertificate (⟨22,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨22,by decide⟩ : ParentId) (⟨22,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed22

namespace Seed23

private theorem seed_lookup : canonicalSeed (⟨23,by decide⟩ : ParentId)=(⟨23,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨23,by decide⟩ : ProductId)=(⟨23,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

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

private theorem history0 : parentHistory (⟨23,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨1,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨23,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary1 :=
  observation_of_lookups _ _ _ _ history0 boundary_1

private theorem history1 : parentHistory (⟨23,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨23,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨23,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨23,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨23,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨23,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history3 boundary_104

private theorem history4 : parentHistory (⟨23,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨23,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history4 boundary_133

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_23 : RawSeedAt 23 := by
  change RawSeedCertificate (⟨23,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨23,by decide⟩ : ParentId) (⟨23,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed23

namespace Seed24

private theorem seed_lookup : canonicalSeed (⟨24,by decide⟩ : ParentId)=(⟨24,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨24,by decide⟩ : ProductId)=(⟨24,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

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

private theorem history0 : parentHistory (⟨24,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨1,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨24,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary1 :=
  observation_of_lookups _ _ _ _ history0 boundary_1

private theorem history1 : parentHistory (⟨24,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨24,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history1 boundary_43

private theorem history2 : parentHistory (⟨24,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨24,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history2 boundary_72

private theorem history3 : parentHistory (⟨24,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨24,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history3 boundary_104

private theorem history4 : parentHistory (⟨24,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨24,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history4 boundary_134

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_24 : RawSeedAt 24 := by
  change RawSeedCertificate (⟨24,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨24,by decide⟩ : ParentId) (⟨24,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary1) (boundaryObservation boundary43) (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed24

namespace Seed25

private theorem seed_lookup : canonicalSeed (⟨25,by decide⟩ : ParentId)=(⟨25,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨25,by decide⟩ : ProductId)=(⟨25,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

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

private theorem history0 : parentHistory (⟨25,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨1,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨25,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary1 :=
  observation_of_lookups _ _ _ _ history0 boundary_1

private theorem history1 : parentHistory (⟨25,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨48,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨25,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary48 :=
  observation_of_lookups _ _ _ _ history1 boundary_48

private theorem history2 : parentHistory (⟨25,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨25,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history2 boundary_86

private theorem history3 : parentHistory (⟨25,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨25,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history3 boundary_104

private theorem history4 : parentHistory (⟨25,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨25,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history4 boundary_133

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary1) (boundaryObservation boundary48) (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary1) (boundaryObservation boundary48) (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary133)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_25 : RawSeedAt 25 := by
  change RawSeedCertificate (⟨25,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨25,by decide⟩ : ParentId) (⟨25,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary1) (boundaryObservation boundary48) (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary133)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed25

namespace Seed26

private theorem seed_lookup : canonicalSeed (⟨26,by decide⟩ : ParentId)=(⟨26,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨26,by decide⟩ : ProductId)=(⟨26,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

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

private theorem history0 : parentHistory (⟨26,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨1,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨26,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary1 :=
  observation_of_lookups _ _ _ _ history0 boundary_1

private theorem history1 : parentHistory (⟨26,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨48,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨26,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary48 :=
  observation_of_lookups _ _ _ _ history1 boundary_48

private theorem history2 : parentHistory (⟨26,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨26,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history2 boundary_86

private theorem history3 : parentHistory (⟨26,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨26,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history3 boundary_104

private theorem history4 : parentHistory (⟨26,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨26,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history4 boundary_134

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary1) (boundaryObservation boundary48) (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary1) (boundaryObservation boundary48) (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary134)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_26 : RawSeedAt 26 := by
  change RawSeedCertificate (⟨26,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨26,by decide⟩ : ParentId) (⟨26,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary1) (boundaryObservation boundary48) (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary134)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed26

namespace Seed27

private theorem seed_lookup : canonicalSeed (⟨27,by decide⟩ : ParentId)=(⟨27,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨27,by decide⟩ : ProductId)=(⟨27,by decide⟩,⟨588,by decide⟩) := by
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

private def boundary96 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary120 : Boundary :=
  ⟨⟨4,by decide⟩,⟨10,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_120 : row (⟨120,by decide⟩ : BaseId)=boundary120 := rfl

private theorem history0 : parentHistory (⟨27,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨27,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨27,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨27,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨27,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨27,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨27,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨96,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨27,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary96 :=
  observation_of_lookups _ _ _ _ history3 boundary_96

private theorem history4 : parentHistory (⟨27,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨120,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨27,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary120 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary96) (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary96) (boundaryObservation boundary120)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_27 : RawSeedAt 27 := by
  change RawSeedCertificate (⟨27,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨27,by decide⟩ : ParentId) (⟨27,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary96) (boundaryObservation boundary120)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed27

namespace Seed28

private theorem seed_lookup : canonicalSeed (⟨28,by decide⟩ : ParentId)=(⟨28,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨28,by decide⟩ : ProductId)=(⟨28,by decide⟩,⟨588,by decide⟩) := by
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

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem history0 : parentHistory (⟨28,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨28,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨28,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨28,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨28,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨28,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨28,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨98,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨28,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary98 :=
  observation_of_lookups _ _ _ _ history3 boundary_98

private theorem history4 : parentHistory (⟨28,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨28,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary98) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary98) (boundaryObservation boundary122)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_28 : RawSeedAt 28 := by
  change RawSeedCertificate (⟨28,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨28,by decide⟩ : ParentId) (⟨28,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary98) (boundaryObservation boundary122)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed28

namespace Seed29

private theorem seed_lookup : canonicalSeed (⟨29,by decide⟩ : ParentId)=(⟨29,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨29,by decide⟩ : ProductId)=(⟨29,by decide⟩,⟨588,by decide⟩) := by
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

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private theorem history0 : parentHistory (⟨29,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨29,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨29,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨29,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨29,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨29,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨29,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨29,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history3 boundary_100

private theorem history4 : parentHistory (⟨29,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨29,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary127)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_29 : RawSeedAt 29 := by
  change RawSeedCertificate (⟨29,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨29,by decide⟩ : ParentId) (⟨29,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary127)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed29

namespace Seed30

private theorem seed_lookup : canonicalSeed (⟨30,by decide⟩ : ParentId)=(⟨30,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨30,by decide⟩ : ProductId)=(⟨30,by decide⟩,⟨588,by decide⟩) := by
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

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private theorem history0 : parentHistory (⟨30,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨30,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨30,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨30,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨30,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨30,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨30,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨30,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history3 boundary_100

private theorem history4 : parentHistory (⟨30,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨30,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary128)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_30 : RawSeedAt 30 := by
  change RawSeedCertificate (⟨30,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨30,by decide⟩ : ParentId) (⟨30,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary128)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed30

namespace Seed31

private theorem seed_lookup : canonicalSeed (⟨31,by decide⟩ : ParentId)=(⟨31,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨31,by decide⟩ : ProductId)=(⟨31,by decide⟩,⟨588,by decide⟩) := by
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

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private theorem history0 : parentHistory (⟨31,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨31,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history0 boundary_2

private theorem history1 : parentHistory (⟨31,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨31,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨31,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨31,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨31,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨31,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history3 boundary_103

private theorem history4 : parentHistory (⟨31,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨31,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary133)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_31 : RawSeedAt 31 := by
  change RawSeedCertificate (⟨31,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨31,by decide⟩ : ParentId) (⟨31,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary2) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary133)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed31

theorem certified : SeedBlock 1 := by
  change ∀ i : Fin 16, RawSeedAt (16+i.val)
  exact Fin.cases (Seed16.seed_at_16)
    (Fin.cases (Seed17.seed_at_17)
    (Fin.cases (Seed18.seed_at_18)
    (Fin.cases (Seed19.seed_at_19)
    (Fin.cases (Seed20.seed_at_20)
    (Fin.cases (Seed21.seed_at_21)
    (Fin.cases (Seed22.seed_at_22)
    (Fin.cases (Seed23.seed_at_23)
    (Fin.cases (Seed24.seed_at_24)
    (Fin.cases (Seed25.seed_at_25)
    (Fin.cases (Seed26.seed_at_26)
    (Fin.cases (Seed27.seed_at_27)
    (Fin.cases (Seed28.seed_at_28)
    (Fin.cases (Seed29.seed_at_29)
    (Fin.cases (Seed30.seed_at_30)
    (Fin.cases (Seed31.seed_at_31)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block001.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block001

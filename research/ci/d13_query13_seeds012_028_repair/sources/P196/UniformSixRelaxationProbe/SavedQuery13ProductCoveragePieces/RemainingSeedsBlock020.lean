import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedStepComposition

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block020

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed320

private theorem seed_lookup : canonicalSeed (⟨320,by decide⟩ : ParentId)=(⟨320,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨320,by decide⟩ : ProductId)=(⟨320,by decide⟩,⟨0,by decide⟩) := by
  decide +kernel

private def boundary17 : Boundary :=
  ⟨⟨0,by decide⟩,⟨8,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_17 : row (⟨17,by decide⟩ : BaseId)=boundary17 := rfl

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private def boundary92 : Boundary :=
  ⟨⟨2,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_92 : row (⟨92,by decide⟩ : BaseId)=boundary92 := rfl

private def boundary107 : Boundary :=
  ⟨⟨3,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_107 : row (⟨107,by decide⟩ : BaseId)=boundary107 := rfl

private def boundary114 : Boundary :=
  ⟨⟨4,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_114 : row (⟨114,by decide⟩ : BaseId)=boundary114 := rfl

private theorem history0 : parentHistory (⟨320,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨17,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨320,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary17 :=
  observation_of_lookups _ _ _ _ history0 boundary_17

private theorem history1 : parentHistory (⟨320,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨320,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history1 boundary_50

private theorem history2 : parentHistory (⟨320,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨92,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨320,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary92 :=
  observation_of_lookups _ _ _ _ history2 boundary_92

private theorem history3 : parentHistory (⟨320,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨107,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨320,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary107 :=
  observation_of_lookups _ _ _ _ history3 boundary_107

private theorem history4 : parentHistory (⟨320,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨114,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨320,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary114 :=
  observation_of_lookups _ _ _ _ history4 boundary_114

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary17)=(⟨1,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨1,by decide⟩ : PackedState)
      (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary92)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary107)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary107) (boundaryObservation boundary114)=(⟨0,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary107) (boundaryObservation boundary114)
    (⟨1,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_320 : RawSeedAt 320 := by
  change RawSeedCertificate (⟨320,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨320,by decide⟩ : ParentId) (⟨320,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary107) (boundaryObservation boundary114)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed320

namespace Seed321

private theorem seed_lookup : canonicalSeed (⟨321,by decide⟩ : ParentId)=(⟨321,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨321,by decide⟩ : ProductId)=(⟨321,by decide⟩,⟨0,by decide⟩) := by
  decide +kernel

private def boundary17 : Boundary :=
  ⟨⟨0,by decide⟩,⟨8,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_17 : row (⟨17,by decide⟩ : BaseId)=boundary17 := rfl

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private def boundary92 : Boundary :=
  ⟨⟨2,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_92 : row (⟨92,by decide⟩ : BaseId)=boundary92 := rfl

private def boundary108 : Boundary :=
  ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary117 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_117 : row (⟨117,by decide⟩ : BaseId)=boundary117 := rfl

private theorem history0 : parentHistory (⟨321,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨17,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨321,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary17 :=
  observation_of_lookups _ _ _ _ history0 boundary_17

private theorem history1 : parentHistory (⟨321,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨321,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history1 boundary_50

private theorem history2 : parentHistory (⟨321,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨92,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨321,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary92 :=
  observation_of_lookups _ _ _ _ history2 boundary_92

private theorem history3 : parentHistory (⟨321,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨108,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨321,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary108 :=
  observation_of_lookups _ _ _ _ history3 boundary_108

private theorem history4 : parentHistory (⟨321,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨117,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨321,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary117 :=
  observation_of_lookups _ _ _ _ history4 boundary_117

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary17)=(⟨1,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨1,by decide⟩ : PackedState)
      (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary92)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary108) (boundaryObservation boundary117)=(⟨0,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary108) (boundaryObservation boundary117)
    (⟨1,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_321 : RawSeedAt 321 := by
  change RawSeedCertificate (⟨321,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨321,by decide⟩ : ParentId) (⟨321,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary108) (boundaryObservation boundary117)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed321

namespace Seed322

private theorem seed_lookup : canonicalSeed (⟨322,by decide⟩ : ParentId)=(⟨322,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨322,by decide⟩ : ProductId)=(⟨322,by decide⟩,⟨0,by decide⟩) := by
  decide +kernel

private def boundary17 : Boundary :=
  ⟨⟨0,by decide⟩,⟨8,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_17 : row (⟨17,by decide⟩ : BaseId)=boundary17 := rfl

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private def boundary92 : Boundary :=
  ⟨⟨2,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_92 : row (⟨92,by decide⟩ : BaseId)=boundary92 := rfl

private def boundary108 : Boundary :=
  ⟨⟨3,by decide⟩,⟨13,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_108 : row (⟨108,by decide⟩ : BaseId)=boundary108 := rfl

private def boundary118 : Boundary :=
  ⟨⟨4,by decide⟩,⟨7,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_118 : row (⟨118,by decide⟩ : BaseId)=boundary118 := rfl

private theorem history0 : parentHistory (⟨322,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨17,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨322,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary17 :=
  observation_of_lookups _ _ _ _ history0 boundary_17

private theorem history1 : parentHistory (⟨322,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨322,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history1 boundary_50

private theorem history2 : parentHistory (⟨322,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨92,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨322,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary92 :=
  observation_of_lookups _ _ _ _ history2 boundary_92

private theorem history3 : parentHistory (⟨322,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨108,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨322,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary108 :=
  observation_of_lookups _ _ _ _ history3 boundary_108

private theorem history4 : parentHistory (⟨322,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨118,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨322,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary118 :=
  observation_of_lookups _ _ _ _ history4 boundary_118

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary17)=(⟨1,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨1,by decide⟩ : PackedState)
      (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary92)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary108)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary108) (boundaryObservation boundary118)=(⟨0,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary108) (boundaryObservation boundary118)
    (⟨1,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_322 : RawSeedAt 322 := by
  change RawSeedCertificate (⟨322,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨322,by decide⟩ : ParentId) (⟨322,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary108) (boundaryObservation boundary118)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed322

namespace Seed323

private theorem seed_lookup : canonicalSeed (⟨323,by decide⟩ : ParentId)=(⟨323,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨323,by decide⟩ : ProductId)=(⟨323,by decide⟩,⟨0,by decide⟩) := by
  decide +kernel

private def boundary17 : Boundary :=
  ⟨⟨0,by decide⟩,⟨8,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_17 : row (⟨17,by decide⟩ : BaseId)=boundary17 := rfl

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private def boundary92 : Boundary :=
  ⟨⟨2,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_92 : row (⟨92,by decide⟩ : BaseId)=boundary92 := rfl

private def boundary109 : Boundary :=
  ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private def boundary125 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_125 : row (⟨125,by decide⟩ : BaseId)=boundary125 := rfl

private theorem history0 : parentHistory (⟨323,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨17,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨323,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary17 :=
  observation_of_lookups _ _ _ _ history0 boundary_17

private theorem history1 : parentHistory (⟨323,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨323,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history1 boundary_50

private theorem history2 : parentHistory (⟨323,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨92,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨323,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary92 :=
  observation_of_lookups _ _ _ _ history2 boundary_92

private theorem history3 : parentHistory (⟨323,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨109,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨323,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary109 :=
  observation_of_lookups _ _ _ _ history3 boundary_109

private theorem history4 : parentHistory (⟨323,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨125,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨323,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary125 :=
  observation_of_lookups _ _ _ _ history4 boundary_125

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary17)=(⟨1,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨1,by decide⟩ : PackedState)
      (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary92)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary109) (boundaryObservation boundary125)=(⟨0,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary109) (boundaryObservation boundary125)
    (⟨1,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_323 : RawSeedAt 323 := by
  change RawSeedCertificate (⟨323,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨323,by decide⟩ : ParentId) (⟨323,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary109) (boundaryObservation boundary125)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed323

namespace Seed324

private theorem seed_lookup : canonicalSeed (⟨324,by decide⟩ : ParentId)=(⟨324,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨324,by decide⟩ : ProductId)=(⟨324,by decide⟩,⟨0,by decide⟩) := by
  decide +kernel

private def boundary17 : Boundary :=
  ⟨⟨0,by decide⟩,⟨8,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_17 : row (⟨17,by decide⟩ : BaseId)=boundary17 := rfl

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private def boundary92 : Boundary :=
  ⟨⟨2,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_92 : row (⟨92,by decide⟩ : BaseId)=boundary92 := rfl

private def boundary109 : Boundary :=
  ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl

private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl

private theorem history0 : parentHistory (⟨324,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨17,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨324,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary17 :=
  observation_of_lookups _ _ _ _ history0 boundary_17

private theorem history1 : parentHistory (⟨324,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨324,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history1 boundary_50

private theorem history2 : parentHistory (⟨324,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨92,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨324,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary92 :=
  observation_of_lookups _ _ _ _ history2 boundary_92

private theorem history3 : parentHistory (⟨324,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨109,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨324,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary109 :=
  observation_of_lookups _ _ _ _ history3 boundary_109

private theorem history4 : parentHistory (⟨324,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨126,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨324,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary126 :=
  observation_of_lookups _ _ _ _ history4 boundary_126

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary17)=(⟨1,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨1,by decide⟩ : PackedState)
      (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary92)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary109)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary109) (boundaryObservation boundary126)=(⟨0,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary109) (boundaryObservation boundary126)
    (⟨1,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_324 : RawSeedAt 324 := by
  change RawSeedCertificate (⟨324,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨324,by decide⟩ : ParentId) (⟨324,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary109) (boundaryObservation boundary126)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed324

namespace Seed325

private theorem seed_lookup : canonicalSeed (⟨325,by decide⟩ : ParentId)=(⟨325,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨325,by decide⟩ : ProductId)=(⟨325,by decide⟩,⟨0,by decide⟩) := by
  decide +kernel

private def boundary17 : Boundary :=
  ⟨⟨0,by decide⟩,⟨8,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_17 : row (⟨17,by decide⟩ : BaseId)=boundary17 := rfl

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private def boundary92 : Boundary :=
  ⟨⟨2,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_92 : row (⟨92,by decide⟩ : BaseId)=boundary92 := rfl

private def boundary110 : Boundary :=
  ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private theorem history0 : parentHistory (⟨325,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨17,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨325,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary17 :=
  observation_of_lookups _ _ _ _ history0 boundary_17

private theorem history1 : parentHistory (⟨325,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨325,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history1 boundary_50

private theorem history2 : parentHistory (⟨325,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨92,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨325,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary92 :=
  observation_of_lookups _ _ _ _ history2 boundary_92

private theorem history3 : parentHistory (⟨325,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨110,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨325,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary110 :=
  observation_of_lookups _ _ _ _ history3 boundary_110

private theorem history4 : parentHistory (⟨325,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨131,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨325,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary131 :=
  observation_of_lookups _ _ _ _ history4 boundary_131

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary17)=(⟨1,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨1,by decide⟩ : PackedState)
      (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary92)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary110) (boundaryObservation boundary131)=(⟨0,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary110) (boundaryObservation boundary131)
    (⟨1,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_325 : RawSeedAt 325 := by
  change RawSeedCertificate (⟨325,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨325,by decide⟩ : ParentId) (⟨325,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary110) (boundaryObservation boundary131)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed325

namespace Seed326

private theorem seed_lookup : canonicalSeed (⟨326,by decide⟩ : ParentId)=(⟨326,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨326,by decide⟩ : ProductId)=(⟨326,by decide⟩,⟨0,by decide⟩) := by
  decide +kernel

private def boundary17 : Boundary :=
  ⟨⟨0,by decide⟩,⟨8,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_17 : row (⟨17,by decide⟩ : BaseId)=boundary17 := rfl

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private def boundary92 : Boundary :=
  ⟨⟨2,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_92 : row (⟨92,by decide⟩ : BaseId)=boundary92 := rfl

private def boundary110 : Boundary :=
  ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private theorem history0 : parentHistory (⟨326,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨17,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨326,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary17 :=
  observation_of_lookups _ _ _ _ history0 boundary_17

private theorem history1 : parentHistory (⟨326,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨326,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history1 boundary_50

private theorem history2 : parentHistory (⟨326,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨92,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨326,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary92 :=
  observation_of_lookups _ _ _ _ history2 boundary_92

private theorem history3 : parentHistory (⟨326,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨110,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨326,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary110 :=
  observation_of_lookups _ _ _ _ history3 boundary_110

private theorem history4 : parentHistory (⟨326,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨132,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨326,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary132 :=
  observation_of_lookups _ _ _ _ history4 boundary_132

private theorem explicit_step0 :
    FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset
      (boundaryObservation boundary17)=(⟨1,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step0

private theorem explicit_step1 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨1,by decide⟩ : PackedState)
      (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step1

private theorem explicit_step2 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary92)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step2

private theorem explicit_step3 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary110)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨0,by decide⟩ : PackedState)
      (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary110) (boundaryObservation boundary132)=(⟨0,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary110) (boundaryObservation boundary132)
    (⟨1,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_326 : RawSeedAt 326 := by
  change RawSeedCertificate (⟨326,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨326,by decide⟩ : ParentId) (⟨326,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary17) (boundaryObservation boundary50) (boundaryObservation boundary92) (boundaryObservation boundary110) (boundaryObservation boundary132)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed326

namespace Seed327

private theorem seed_lookup : canonicalSeed (⟨327,by decide⟩ : ParentId)=(⟨327,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨327,by decide⟩ : ProductId)=(⟨327,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨327,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨327,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨327,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨327,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨327,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨327,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨327,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨96,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨327,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary96 :=
  observation_of_lookups _ _ _ _ history3 boundary_96

private theorem history4 : parentHistory (⟨327,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨120,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨327,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary120 :=
  observation_of_lookups _ _ _ _ history4 boundary_120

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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary96) (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary96) (boundaryObservation boundary120)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_327 : RawSeedAt 327 := by
  change RawSeedCertificate (⟨327,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨327,by decide⟩ : ParentId) (⟨327,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary96) (boundaryObservation boundary120)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed327

namespace Seed328

private theorem seed_lookup : canonicalSeed (⟨328,by decide⟩ : ParentId)=(⟨328,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨328,by decide⟩ : ProductId)=(⟨328,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨328,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨328,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨328,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨328,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨328,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨328,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨328,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨98,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨328,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary98 :=
  observation_of_lookups _ _ _ _ history3 boundary_98

private theorem history4 : parentHistory (⟨328,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨328,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary98) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary98) (boundaryObservation boundary122)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_328 : RawSeedAt 328 := by
  change RawSeedCertificate (⟨328,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨328,by decide⟩ : ParentId) (⟨328,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary98) (boundaryObservation boundary122)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed328

namespace Seed329

private theorem seed_lookup : canonicalSeed (⟨329,by decide⟩ : ParentId)=(⟨329,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨329,by decide⟩ : ProductId)=(⟨329,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨329,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨329,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨329,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨329,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨329,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨329,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨329,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨329,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history3 boundary_100

private theorem history4 : parentHistory (⟨329,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨329,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary127)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary127)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_329 : RawSeedAt 329 := by
  change RawSeedCertificate (⟨329,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨329,by decide⟩ : ParentId) (⟨329,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary127)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed329

namespace Seed330

private theorem seed_lookup : canonicalSeed (⟨330,by decide⟩ : ParentId)=(⟨330,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨330,by decide⟩ : ProductId)=(⟨330,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨330,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨330,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨330,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨330,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨330,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨330,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨330,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨330,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history3 boundary_100

private theorem history4 : parentHistory (⟨330,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨330,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary128)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary128)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_330 : RawSeedAt 330 := by
  change RawSeedCertificate (⟨330,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨330,by decide⟩ : ParentId) (⟨330,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary100) (boundaryObservation boundary128)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed330

namespace Seed331

private theorem seed_lookup : canonicalSeed (⟨331,by decide⟩ : ParentId)=(⟨331,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨331,by decide⟩ : ProductId)=(⟨331,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨331,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨331,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨331,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨331,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨331,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨331,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨331,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨331,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history3 boundary_103

private theorem history4 : parentHistory (⟨331,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨331,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary133)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary133)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_331 : RawSeedAt 331 := by
  change RawSeedCertificate (⟨331,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨331,by decide⟩ : ParentId) (⟨331,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary133)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed331

namespace Seed332

private theorem seed_lookup : canonicalSeed (⟨332,by decide⟩ : ParentId)=(⟨332,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨332,by decide⟩ : ProductId)=(⟨332,by decide⟩,⟨588,by decide⟩) := by
  decide +kernel

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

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

private theorem history0 : parentHistory (⟨332,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨332,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨332,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨332,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨332,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨60,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨332,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary60 :=
  observation_of_lookups _ _ _ _ history2 boundary_60

private theorem history3 : parentHistory (⟨332,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨332,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history3 boundary_103

private theorem history4 : parentHistory (⟨332,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨332,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary134)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary134)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_332 : RawSeedAt 332 := by
  change RawSeedCertificate (⟨332,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨332,by decide⟩ : ParentId) (⟨332,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary60) (boundaryObservation boundary103) (boundaryObservation boundary134)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed332

namespace Seed333

private theorem seed_lookup : canonicalSeed (⟨333,by decide⟩ : ParentId)=(⟨333,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨333,by decide⟩ : ProductId)=(⟨333,by decide⟩,⟨588,by decide⟩) := by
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

private def boundary96 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary120 : Boundary :=
  ⟨⟨4,by decide⟩,⟨10,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_120 : row (⟨120,by decide⟩ : BaseId)=boundary120 := rfl

private theorem history0 : parentHistory (⟨333,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨333,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨333,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨333,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨333,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨333,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨333,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨96,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨333,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary96 :=
  observation_of_lookups _ _ _ _ history3 boundary_96

private theorem history4 : parentHistory (⟨333,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨120,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨333,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary120 :=
  observation_of_lookups _ _ _ _ history4 boundary_120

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
      (boundaryObservation boundary96)=(⟨392,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step3

private theorem explicit_step4 :
    FiniteTenRowGapMonitor.packedDelta
      (⟨392,by decide⟩ : PackedState)
      (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  decide +kernel
#check explicit_step4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary96) (boundaryObservation boundary120)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary96) (boundaryObservation boundary120)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_333 : RawSeedAt 333 := by
  change RawSeedCertificate (⟨333,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨333,by decide⟩ : ParentId) (⟨333,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary96) (boundaryObservation boundary120)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed333

namespace Seed334

private theorem seed_lookup : canonicalSeed (⟨334,by decide⟩ : ParentId)=(⟨334,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨334,by decide⟩ : ProductId)=(⟨334,by decide⟩,⟨588,by decide⟩) := by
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

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary121 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_121 : row (⟨121,by decide⟩ : BaseId)=boundary121 := rfl

private theorem history0 : parentHistory (⟨334,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨334,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨334,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨334,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨334,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨334,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨334,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨98,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨334,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary98 :=
  observation_of_lookups _ _ _ _ history3 boundary_98

private theorem history4 : parentHistory (⟨334,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨121,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨334,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary121 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary121)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary121)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_334 : RawSeedAt 334 := by
  change RawSeedCertificate (⟨334,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨334,by decide⟩ : ParentId) (⟨334,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary121)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed334

namespace Seed335

private theorem seed_lookup : canonicalSeed (⟨335,by decide⟩ : ParentId)=(⟨335,by decide⟩ : ProductId) := by
  decide +kernel
private theorem payload_lookup : productPayload (⟨335,by decide⟩ : ProductId)=(⟨335,by decide⟩,⟨588,by decide⟩) := by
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

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private theorem history0 : parentHistory (⟨335,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation0 : observe (parentHistory (⟨335,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history0 boundary_20

private theorem history1 : parentHistory (⟨335,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation1 : observe (parentHistory (⟨335,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history1 boundary_41

private theorem history2 : parentHistory (⟨335,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨61,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation2 : observe (parentHistory (⟨335,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary61 :=
  observation_of_lookups _ _ _ _ history2 boundary_61

private theorem history3 : parentHistory (⟨335,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨98,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation3 : observe (parentHistory (⟨335,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary98 :=
  observation_of_lookups _ _ _ _ history3 boundary_98

private theorem history4 : parentHistory (⟨335,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := by
  decide +kernel
private theorem observation4 : observe (parentHistory (⟨335,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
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

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary122)=(⟨588,by decide⟩ : PackedState) := by
  exact UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary122)
    (⟨0,by decide⟩ : PackedState) (⟨0,by decide⟩ : PackedState) (⟨196,by decide⟩ : PackedState) (⟨392,by decide⟩ : PackedState) (⟨588,by decide⟩ : PackedState)
    explicit_step0 explicit_step1 explicit_step2 explicit_step3 explicit_step4
#check explicit_five_scan

theorem seed_at_335 : RawSeedAt 335 := by
  change RawSeedCertificate (⟨335,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨335,by decide⟩ : ParentId) (⟨335,by decide⟩ : ProductId) (⟨588,by decide⟩ : PackedState)
    (boundaryObservation boundary20) (boundaryObservation boundary41) (boundaryObservation boundary61) (boundaryObservation boundary98) (boundaryObservation boundary122)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed335

theorem certified : SeedBlock 20 := by
  change ∀ i : Fin 16, RawSeedAt (320+i.val)
  exact Fin.cases (Seed320.seed_at_320)
    (Fin.cases (Seed321.seed_at_321)
    (Fin.cases (Seed322.seed_at_322)
    (Fin.cases (Seed323.seed_at_323)
    (Fin.cases (Seed324.seed_at_324)
    (Fin.cases (Seed325.seed_at_325)
    (Fin.cases (Seed326.seed_at_326)
    (Fin.cases (Seed327.seed_at_327)
    (Fin.cases (Seed328.seed_at_328)
    (Fin.cases (Seed329.seed_at_329)
    (Fin.cases (Seed330.seed_at_330)
    (Fin.cases (Seed331.seed_at_331)
    (Fin.cases (Seed332.seed_at_332)
    (Fin.cases (Seed333.seed_at_333)
    (Fin.cases (Seed334.seed_at_334)
    (Fin.cases (Seed335.seed_at_335)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block020.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block020

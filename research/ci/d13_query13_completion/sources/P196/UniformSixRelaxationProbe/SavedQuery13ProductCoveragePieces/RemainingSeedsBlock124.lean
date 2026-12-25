import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block124

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed1984

private theorem seed_lookup : canonicalSeed (⟨1984,by decide⟩ : ParentId)=(⟨1984,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1984,by decide⟩ : ProductId)=(⟨1984,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary146 : Boundary :=
  ⟨⟨5,by decide⟩,⟨8,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_146 : row (⟨146,by decide⟩ : BaseId)=boundary146 := rfl

private def boundary40 : Boundary :=
  ⟨⟨0,by decide⟩,⟨17,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_40 : row (⟨40,by decide⟩ : BaseId)=boundary40 := rfl

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private theorem history0 : parentHistory (⟨1984,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1984,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history0 boundary_104

private theorem history1 : parentHistory (⟨1984,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1984,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history1 boundary_133

private theorem history2 : parentHistory (⟨1984,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1984,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history2 boundary_146

private theorem history3 : parentHistory (⟨1984,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨40,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1984,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary40 :=
  observation_of_lookups _ _ _ _ history3 boundary_40

private theorem history4 : parentHistory (⟨1984,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1984,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history4 boundary_50

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary146) (boundaryObservation boundary40) (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1984 : RawSeedAt 1984 := by
  change RawSeedCertificate (⟨1984,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1984,by decide⟩ : ParentId) (⟨1984,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary146) (boundaryObservation boundary40) (boundaryObservation boundary50)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1984

namespace Seed1985

private theorem seed_lookup : canonicalSeed (⟨1985,by decide⟩ : ParentId)=(⟨1985,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1985,by decide⟩ : ProductId)=(⟨1985,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private def boundary146 : Boundary :=
  ⟨⟨5,by decide⟩,⟨8,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_146 : row (⟨146,by decide⟩ : BaseId)=boundary146 := rfl

private def boundary40 : Boundary :=
  ⟨⟨0,by decide⟩,⟨17,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_40 : row (⟨40,by decide⟩ : BaseId)=boundary40 := rfl

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private theorem history0 : parentHistory (⟨1985,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1985,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history0 boundary_104

private theorem history1 : parentHistory (⟨1985,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1985,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history1 boundary_134

private theorem history2 : parentHistory (⟨1985,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1985,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history2 boundary_146

private theorem history3 : parentHistory (⟨1985,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨40,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1985,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary40 :=
  observation_of_lookups _ _ _ _ history3 boundary_40

private theorem history4 : parentHistory (⟨1985,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1985,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history4 boundary_50

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary40) (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1985 : RawSeedAt 1985 := by
  change RawSeedCertificate (⟨1985,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1985,by decide⟩ : ParentId) (⟨1985,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary40) (boundaryObservation boundary50)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1985

namespace Seed1986

private theorem seed_lookup : canonicalSeed (⟨1986,by decide⟩ : ParentId)=(⟨1986,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1986,by decide⟩ : ProductId)=(⟨1986,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary135 : Boundary :=
  ⟨⟨5,by decide⟩,⟨0,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_135 : row (⟨135,by decide⟩ : BaseId)=boundary135 := rfl

private def boundary6 : Boundary :=
  ⟨⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_6 : row (⟨6,by decide⟩ : BaseId)=boundary6 := rfl

private def boundary44 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_44 : row (⟨44,by decide⟩ : BaseId)=boundary44 := rfl

private theorem history0 : parentHistory (⟨1986,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1986,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1986,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1986,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1986,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨135,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1986,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary135 :=
  observation_of_lookups _ _ _ _ history2 boundary_135

private theorem history3 : parentHistory (⟨1986,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨6,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1986,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary6 :=
  observation_of_lookups _ _ _ _ history3 boundary_6

private theorem history4 : parentHistory (⟨1986,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨44,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1986,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary44 :=
  observation_of_lookups _ _ _ _ history4 boundary_44

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary135) (boundaryObservation boundary6) (boundaryObservation boundary44)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1986 : RawSeedAt 1986 := by
  change RawSeedCertificate (⟨1986,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1986,by decide⟩ : ParentId) (⟨1986,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary135) (boundaryObservation boundary6) (boundaryObservation boundary44)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1986

namespace Seed1987

private theorem seed_lookup : canonicalSeed (⟨1987,by decide⟩ : ParentId)=(⟨1987,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1987,by decide⟩ : ProductId)=(⟨1987,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary136 : Boundary :=
  ⟨⟨5,by decide⟩,⟨1,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_136 : row (⟨136,by decide⟩ : BaseId)=boundary136 := rfl

private def boundary11 : Boundary :=
  ⟨⟨0,by decide⟩,⟨4,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_11 : row (⟨11,by decide⟩ : BaseId)=boundary11 := rfl

private def boundary57 : Boundary :=
  ⟨⟨1,by decide⟩,⟨14,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_57 : row (⟨57,by decide⟩ : BaseId)=boundary57 := rfl

private theorem history0 : parentHistory (⟨1987,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1987,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1987,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1987,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1987,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨136,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1987,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary136 :=
  observation_of_lookups _ _ _ _ history2 boundary_136

private theorem history3 : parentHistory (⟨1987,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨11,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1987,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary11 :=
  observation_of_lookups _ _ _ _ history3 boundary_11

private theorem history4 : parentHistory (⟨1987,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨57,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1987,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary57 :=
  observation_of_lookups _ _ _ _ history4 boundary_57

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary11) (boundaryObservation boundary57)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1987 : RawSeedAt 1987 := by
  change RawSeedCertificate (⟨1987,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1987,by decide⟩ : ParentId) (⟨1987,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary11) (boundaryObservation boundary57)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1987

namespace Seed1988

private theorem seed_lookup : canonicalSeed (⟨1988,by decide⟩ : ParentId)=(⟨1988,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1988,by decide⟩ : ProductId)=(⟨1988,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary137 : Boundary :=
  ⟨⟨5,by decide⟩,⟨2,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_137 : row (⟨137,by decide⟩ : BaseId)=boundary137 := rfl

private def boundary16 : Boundary :=
  ⟨⟨0,by decide⟩,⟨6,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_16 : row (⟨16,by decide⟩ : BaseId)=boundary16 := rfl

private def boundary59 : Boundary :=
  ⟨⟨1,by decide⟩,⟨16,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_59 : row (⟨59,by decide⟩ : BaseId)=boundary59 := rfl

private theorem history0 : parentHistory (⟨1988,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1988,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1988,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1988,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1988,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨137,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1988,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary137 :=
  observation_of_lookups _ _ _ _ history2 boundary_137

private theorem history3 : parentHistory (⟨1988,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨16,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1988,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary16 :=
  observation_of_lookups _ _ _ _ history3 boundary_16

private theorem history4 : parentHistory (⟨1988,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨59,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1988,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary59 :=
  observation_of_lookups _ _ _ _ history4 boundary_59

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary16) (boundaryObservation boundary59)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1988 : RawSeedAt 1988 := by
  change RawSeedCertificate (⟨1988,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1988,by decide⟩ : ParentId) (⟨1988,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary16) (boundaryObservation boundary59)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1988

namespace Seed1989

private theorem seed_lookup : canonicalSeed (⟨1989,by decide⟩ : ParentId)=(⟨1989,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1989,by decide⟩ : ProductId)=(⟨1989,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary138 : Boundary :=
  ⟨⟨5,by decide⟩,⟨4,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_138 : row (⟨138,by decide⟩ : BaseId)=boundary138 := rfl

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

private def boundary41 : Boundary :=
  ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_41 : row (⟨41,by decide⟩ : BaseId)=boundary41 := rfl

private theorem history0 : parentHistory (⟨1989,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1989,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1989,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1989,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1989,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨138,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1989,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary138 :=
  observation_of_lookups _ _ _ _ history2 boundary_138

private theorem history3 : parentHistory (⟨1989,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1989,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history3 boundary_20

private theorem history4 : parentHistory (⟨1989,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨41,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1989,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary41 :=
  observation_of_lookups _ _ _ _ history4 boundary_41

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20) (boundaryObservation boundary41)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1989 : RawSeedAt 1989 := by
  change RawSeedCertificate (⟨1989,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1989,by decide⟩ : ParentId) (⟨1989,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20) (boundaryObservation boundary41)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1989

namespace Seed1990

private theorem seed_lookup : canonicalSeed (⟨1990,by decide⟩ : ParentId)=(⟨1990,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1990,by decide⟩ : ProductId)=(⟨1990,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary138 : Boundary :=
  ⟨⟨5,by decide⟩,⟨4,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_138 : row (⟨138,by decide⟩ : BaseId)=boundary138 := rfl

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

private def boundary42 : Boundary :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_42 : row (⟨42,by decide⟩ : BaseId)=boundary42 := rfl

private theorem history0 : parentHistory (⟨1990,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1990,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1990,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1990,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1990,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨138,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1990,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary138 :=
  observation_of_lookups _ _ _ _ history2 boundary_138

private theorem history3 : parentHistory (⟨1990,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1990,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history3 boundary_20

private theorem history4 : parentHistory (⟨1990,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨42,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1990,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary42 :=
  observation_of_lookups _ _ _ _ history4 boundary_42

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20) (boundaryObservation boundary42)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1990 : RawSeedAt 1990 := by
  change RawSeedCertificate (⟨1990,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1990,by decide⟩ : ParentId) (⟨1990,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20) (boundaryObservation boundary42)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1990

namespace Seed1991

private theorem seed_lookup : canonicalSeed (⟨1991,by decide⟩ : ParentId)=(⟨1991,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1991,by decide⟩ : ProductId)=(⟨1991,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary138 : Boundary :=
  ⟨⟨5,by decide⟩,⟨4,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_138 : row (⟨138,by decide⟩ : BaseId)=boundary138 := rfl

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

private def boundary43 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_43 : row (⟨43,by decide⟩ : BaseId)=boundary43 := rfl

private theorem history0 : parentHistory (⟨1991,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1991,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1991,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1991,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1991,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨138,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1991,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary138 :=
  observation_of_lookups _ _ _ _ history2 boundary_138

private theorem history3 : parentHistory (⟨1991,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1991,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history3 boundary_20

private theorem history4 : parentHistory (⟨1991,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨43,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1991,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary43 :=
  observation_of_lookups _ _ _ _ history4 boundary_43

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20) (boundaryObservation boundary43)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1991 : RawSeedAt 1991 := by
  change RawSeedCertificate (⟨1991,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1991,by decide⟩ : ParentId) (⟨1991,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20) (boundaryObservation boundary43)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1991

namespace Seed1992

private theorem seed_lookup : canonicalSeed (⟨1992,by decide⟩ : ParentId)=(⟨1992,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1992,by decide⟩ : ProductId)=(⟨1992,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary138 : Boundary :=
  ⟨⟨5,by decide⟩,⟨4,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_138 : row (⟨138,by decide⟩ : BaseId)=boundary138 := rfl

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

private def boundary48 : Boundary :=
  ⟨⟨1,by decide⟩,⟨7,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_48 : row (⟨48,by decide⟩ : BaseId)=boundary48 := rfl

private theorem history0 : parentHistory (⟨1992,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1992,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1992,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1992,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1992,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨138,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1992,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary138 :=
  observation_of_lookups _ _ _ _ history2 boundary_138

private theorem history3 : parentHistory (⟨1992,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1992,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history3 boundary_20

private theorem history4 : parentHistory (⟨1992,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨48,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1992,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary48 :=
  observation_of_lookups _ _ _ _ history4 boundary_48

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20) (boundaryObservation boundary48)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1992 : RawSeedAt 1992 := by
  change RawSeedCertificate (⟨1992,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1992,by decide⟩ : ParentId) (⟨1992,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20) (boundaryObservation boundary48)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1992

namespace Seed1993

private theorem seed_lookup : canonicalSeed (⟨1993,by decide⟩ : ParentId)=(⟨1993,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1993,by decide⟩ : ProductId)=(⟨1993,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary140 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_140 : row (⟨140,by decide⟩ : BaseId)=boundary140 := rfl

private def boundary24 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_24 : row (⟨24,by decide⟩ : BaseId)=boundary24 := rfl

private def boundary45 : Boundary :=
  ⟨⟨1,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_45 : row (⟨45,by decide⟩ : BaseId)=boundary45 := rfl

private theorem history0 : parentHistory (⟨1993,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1993,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1993,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1993,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1993,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨140,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1993,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary140 :=
  observation_of_lookups _ _ _ _ history2 boundary_140

private theorem history3 : parentHistory (⟨1993,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨24,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1993,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary24 :=
  observation_of_lookups _ _ _ _ history3 boundary_24

private theorem history4 : parentHistory (⟨1993,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨45,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1993,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary45 :=
  observation_of_lookups _ _ _ _ history4 boundary_45

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary24) (boundaryObservation boundary45)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1993 : RawSeedAt 1993 := by
  change RawSeedCertificate (⟨1993,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1993,by decide⟩ : ParentId) (⟨1993,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary24) (boundaryObservation boundary45)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1993

namespace Seed1994

private theorem seed_lookup : canonicalSeed (⟨1994,by decide⟩ : ParentId)=(⟨1994,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1994,by decide⟩ : ProductId)=(⟨1994,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary140 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_140 : row (⟨140,by decide⟩ : BaseId)=boundary140 := rfl

private def boundary24 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_24 : row (⟨24,by decide⟩ : BaseId)=boundary24 := rfl

private def boundary46 : Boundary :=
  ⟨⟨1,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_46 : row (⟨46,by decide⟩ : BaseId)=boundary46 := rfl

private theorem history0 : parentHistory (⟨1994,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1994,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1994,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1994,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1994,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨140,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1994,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary140 :=
  observation_of_lookups _ _ _ _ history2 boundary_140

private theorem history3 : parentHistory (⟨1994,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨24,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1994,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary24 :=
  observation_of_lookups _ _ _ _ history3 boundary_24

private theorem history4 : parentHistory (⟨1994,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨46,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1994,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary46 :=
  observation_of_lookups _ _ _ _ history4 boundary_46

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary24) (boundaryObservation boundary46)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1994 : RawSeedAt 1994 := by
  change RawSeedCertificate (⟨1994,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1994,by decide⟩ : ParentId) (⟨1994,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary24) (boundaryObservation boundary46)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1994

namespace Seed1995

private theorem seed_lookup : canonicalSeed (⟨1995,by decide⟩ : ParentId)=(⟨1995,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1995,by decide⟩ : ProductId)=(⟨1995,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary140 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_140 : row (⟨140,by decide⟩ : BaseId)=boundary140 := rfl

private def boundary24 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_24 : row (⟨24,by decide⟩ : BaseId)=boundary24 := rfl

private def boundary49 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_49 : row (⟨49,by decide⟩ : BaseId)=boundary49 := rfl

private theorem history0 : parentHistory (⟨1995,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1995,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1995,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1995,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1995,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨140,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1995,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary140 :=
  observation_of_lookups _ _ _ _ history2 boundary_140

private theorem history3 : parentHistory (⟨1995,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨24,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1995,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary24 :=
  observation_of_lookups _ _ _ _ history3 boundary_24

private theorem history4 : parentHistory (⟨1995,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨49,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1995,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary49 :=
  observation_of_lookups _ _ _ _ history4 boundary_49

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary24) (boundaryObservation boundary49)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1995 : RawSeedAt 1995 := by
  change RawSeedCertificate (⟨1995,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1995,by decide⟩ : ParentId) (⟨1995,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary24) (boundaryObservation boundary49)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1995

namespace Seed1996

private theorem seed_lookup : canonicalSeed (⟨1996,by decide⟩ : ParentId)=(⟨1996,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1996,by decide⟩ : ProductId)=(⟨1996,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary142 : Boundary :=
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_142 : row (⟨142,by decide⟩ : BaseId)=boundary142 := rfl

private def boundary28 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_28 : row (⟨28,by decide⟩ : BaseId)=boundary28 := rfl

private def boundary51 : Boundary :=
  ⟨⟨1,by decide⟩,⟨9,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_51 : row (⟨51,by decide⟩ : BaseId)=boundary51 := rfl

private theorem history0 : parentHistory (⟨1996,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1996,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1996,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1996,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1996,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1996,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history2 boundary_142

private theorem history3 : parentHistory (⟨1996,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨28,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1996,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary28 :=
  observation_of_lookups _ _ _ _ history3 boundary_28

private theorem history4 : parentHistory (⟨1996,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨51,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1996,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary51 :=
  observation_of_lookups _ _ _ _ history4 boundary_51

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28) (boundaryObservation boundary51)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1996 : RawSeedAt 1996 := by
  change RawSeedCertificate (⟨1996,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1996,by decide⟩ : ParentId) (⟨1996,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28) (boundaryObservation boundary51)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1996

namespace Seed1997

private theorem seed_lookup : canonicalSeed (⟨1997,by decide⟩ : ParentId)=(⟨1997,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1997,by decide⟩ : ProductId)=(⟨1997,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary142 : Boundary :=
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_142 : row (⟨142,by decide⟩ : BaseId)=boundary142 := rfl

private def boundary28 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_28 : row (⟨28,by decide⟩ : BaseId)=boundary28 := rfl

private def boundary53 : Boundary :=
  ⟨⟨1,by decide⟩,⟨10,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_53 : row (⟨53,by decide⟩ : BaseId)=boundary53 := rfl

private theorem history0 : parentHistory (⟨1997,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1997,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1997,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1997,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1997,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1997,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history2 boundary_142

private theorem history3 : parentHistory (⟨1997,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨28,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1997,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary28 :=
  observation_of_lookups _ _ _ _ history3 boundary_28

private theorem history4 : parentHistory (⟨1997,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨53,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1997,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary53 :=
  observation_of_lookups _ _ _ _ history4 boundary_53

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28) (boundaryObservation boundary53)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1997 : RawSeedAt 1997 := by
  change RawSeedCertificate (⟨1997,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1997,by decide⟩ : ParentId) (⟨1997,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28) (boundaryObservation boundary53)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1997

namespace Seed1998

private theorem seed_lookup : canonicalSeed (⟨1998,by decide⟩ : ParentId)=(⟨1998,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1998,by decide⟩ : ProductId)=(⟨1998,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary142 : Boundary :=
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_142 : row (⟨142,by decide⟩ : BaseId)=boundary142 := rfl

private def boundary28 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_28 : row (⟨28,by decide⟩ : BaseId)=boundary28 := rfl

private def boundary54 : Boundary :=
  ⟨⟨1,by decide⟩,⟨11,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_54 : row (⟨54,by decide⟩ : BaseId)=boundary54 := rfl

private theorem history0 : parentHistory (⟨1998,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1998,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1998,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1998,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1998,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1998,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history2 boundary_142

private theorem history3 : parentHistory (⟨1998,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨28,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1998,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary28 :=
  observation_of_lookups _ _ _ _ history3 boundary_28

private theorem history4 : parentHistory (⟨1998,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨54,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1998,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary54 :=
  observation_of_lookups _ _ _ _ history4 boundary_54

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28) (boundaryObservation boundary54)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1998 : RawSeedAt 1998 := by
  change RawSeedCertificate (⟨1998,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1998,by decide⟩ : ParentId) (⟨1998,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28) (boundaryObservation boundary54)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1998

namespace Seed1999

private theorem seed_lookup : canonicalSeed (⟨1999,by decide⟩ : ParentId)=(⟨1999,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1999,by decide⟩ : ProductId)=(⟨1999,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary142 : Boundary :=
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_142 : row (⟨142,by decide⟩ : BaseId)=boundary142 := rfl

private def boundary28 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_28 : row (⟨28,by decide⟩ : BaseId)=boundary28 := rfl

private def boundary55 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_55 : row (⟨55,by decide⟩ : BaseId)=boundary55 := rfl

private theorem history0 : parentHistory (⟨1999,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1999,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history0 boundary_105

private theorem history1 : parentHistory (⟨1999,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1999,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history1 boundary_119

private theorem history2 : parentHistory (⟨1999,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1999,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history2 boundary_142

private theorem history3 : parentHistory (⟨1999,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨28,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1999,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary28 :=
  observation_of_lookups _ _ _ _ history3 boundary_28

private theorem history4 : parentHistory (⟨1999,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨55,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1999,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary55 :=
  observation_of_lookups _ _ _ _ history4 boundary_55

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28) (boundaryObservation boundary55)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1999 : RawSeedAt 1999 := by
  change RawSeedCertificate (⟨1999,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1999,by decide⟩ : ParentId) (⟨1999,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28) (boundaryObservation boundary55)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1999

theorem certified : SeedBlock 124 := by
  change ∀ i : Fin 16, RawSeedAt (1984+i.val)
  exact Fin.cases (Seed1984.seed_at_1984)
    (Fin.cases (Seed1985.seed_at_1985)
    (Fin.cases (Seed1986.seed_at_1986)
    (Fin.cases (Seed1987.seed_at_1987)
    (Fin.cases (Seed1988.seed_at_1988)
    (Fin.cases (Seed1989.seed_at_1989)
    (Fin.cases (Seed1990.seed_at_1990)
    (Fin.cases (Seed1991.seed_at_1991)
    (Fin.cases (Seed1992.seed_at_1992)
    (Fin.cases (Seed1993.seed_at_1993)
    (Fin.cases (Seed1994.seed_at_1994)
    (Fin.cases (Seed1995.seed_at_1995)
    (Fin.cases (Seed1996.seed_at_1996)
    (Fin.cases (Seed1997.seed_at_1997)
    (Fin.cases (Seed1998.seed_at_1998)
    (Fin.cases (Seed1999.seed_at_1999)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block124.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block124

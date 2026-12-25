import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block104

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed1664

private theorem seed_lookup : canonicalSeed (⟨1664,by decide⟩ : ParentId)=(⟨1664,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1664,by decide⟩ : ProductId)=(⟨1664,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary145 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_145 : row (⟨145,by decide⟩ : BaseId)=boundary145 := rfl

private def boundary33 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_33 : row (⟨33,by decide⟩ : BaseId)=boundary33 := rfl

private theorem history0 : parentHistory (⟨1664,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1664,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1664,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1664,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1664,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1664,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1664,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨145,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1664,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary145 :=
  observation_of_lookups _ _ _ _ history3 boundary_145

private theorem history4 : parentHistory (⟨1664,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨33,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1664,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary33 :=
  observation_of_lookups _ _ _ _ history4 boundary_33

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary33)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1664 : RawSeedAt 1664 := by
  change RawSeedCertificate (⟨1664,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1664,by decide⟩ : ParentId) (⟨1664,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary33)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1664

namespace Seed1665

private theorem seed_lookup : canonicalSeed (⟨1665,by decide⟩ : ParentId)=(⟨1665,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1665,by decide⟩ : ProductId)=(⟨1665,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary145 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_145 : row (⟨145,by decide⟩ : BaseId)=boundary145 := rfl

private def boundary34 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_34 : row (⟨34,by decide⟩ : BaseId)=boundary34 := rfl

private theorem history0 : parentHistory (⟨1665,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1665,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1665,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1665,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1665,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1665,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1665,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨145,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1665,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary145 :=
  observation_of_lookups _ _ _ _ history3 boundary_145

private theorem history4 : parentHistory (⟨1665,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨34,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1665,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary34 :=
  observation_of_lookups _ _ _ _ history4 boundary_34

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary34)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1665 : RawSeedAt 1665 := by
  change RawSeedCertificate (⟨1665,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1665,by decide⟩ : ParentId) (⟨1665,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary34)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1665

namespace Seed1666

private theorem seed_lookup : canonicalSeed (⟨1666,by decide⟩ : ParentId)=(⟨1666,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1666,by decide⟩ : ProductId)=(⟨1666,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary149 : Boundary :=
  ⟨⟨5,by decide⟩,⟨9,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_149 : row (⟨149,by decide⟩ : BaseId)=boundary149 := rfl

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

private theorem history0 : parentHistory (⟨1666,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1666,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1666,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1666,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1666,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1666,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1666,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨149,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1666,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary149 :=
  observation_of_lookups _ _ _ _ history3 boundary_149

private theorem history4 : parentHistory (⟨1666,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1666,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history4 boundary_20

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary149) (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1666 : RawSeedAt 1666 := by
  change RawSeedCertificate (⟨1666,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1666,by decide⟩ : ParentId) (⟨1666,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary149) (boundaryObservation boundary20)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1666

namespace Seed1667

private theorem seed_lookup : canonicalSeed (⟨1667,by decide⟩ : ParentId)=(⟨1667,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1667,by decide⟩ : ProductId)=(⟨1667,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary99 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary148 : Boundary :=
  ⟨⟨5,by decide⟩,⟨9,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_148 : row (⟨148,by decide⟩ : BaseId)=boundary148 := rfl

private def boundary0 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_0 : row (⟨0,by decide⟩ : BaseId)=boundary0 := rfl

private theorem history0 : parentHistory (⟨1667,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1667,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1667,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨99,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1667,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary99 :=
  observation_of_lookups _ _ _ _ history1 boundary_99

private theorem history2 : parentHistory (⟨1667,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨123,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1667,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary123 :=
  observation_of_lookups _ _ _ _ history2 boundary_123

private theorem history3 : parentHistory (⟨1667,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨148,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1667,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary148 :=
  observation_of_lookups _ _ _ _ history3 boundary_148

private theorem history4 : parentHistory (⟨1667,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨0,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1667,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary0 :=
  observation_of_lookups _ _ _ _ history4 boundary_0

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary99) (boundaryObservation boundary123) (boundaryObservation boundary148) (boundaryObservation boundary0)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1667 : RawSeedAt 1667 := by
  change RawSeedCertificate (⟨1667,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1667,by decide⟩ : ParentId) (⟨1667,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary99) (boundaryObservation boundary123) (boundaryObservation boundary148) (boundaryObservation boundary0)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1667

namespace Seed1668

private theorem seed_lookup : canonicalSeed (⟨1668,by decide⟩ : ParentId)=(⟨1668,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1668,by decide⟩ : ProductId)=(⟨1668,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary99 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary148 : Boundary :=
  ⟨⟨5,by decide⟩,⟨9,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_148 : row (⟨148,by decide⟩ : BaseId)=boundary148 := rfl

private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

private theorem history0 : parentHistory (⟨1668,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1668,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1668,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨99,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1668,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary99 :=
  observation_of_lookups _ _ _ _ history1 boundary_99

private theorem history2 : parentHistory (⟨1668,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨123,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1668,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary123 :=
  observation_of_lookups _ _ _ _ history2 boundary_123

private theorem history3 : parentHistory (⟨1668,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨148,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1668,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary148 :=
  observation_of_lookups _ _ _ _ history3 boundary_148

private theorem history4 : parentHistory (⟨1668,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨1,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1668,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary1 :=
  observation_of_lookups _ _ _ _ history4 boundary_1

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary99) (boundaryObservation boundary123) (boundaryObservation boundary148) (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1668 : RawSeedAt 1668 := by
  change RawSeedCertificate (⟨1668,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1668,by decide⟩ : ParentId) (⟨1668,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary99) (boundaryObservation boundary123) (boundaryObservation boundary148) (boundaryObservation boundary1)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1668

namespace Seed1669

private theorem seed_lookup : canonicalSeed (⟨1669,by decide⟩ : ParentId)=(⟨1669,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1669,by decide⟩ : ProductId)=(⟨1669,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary99 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary151 : Boundary :=
  ⟨⟨5,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_151 : row (⟨151,by decide⟩ : BaseId)=boundary151 := rfl

private def boundary4 : Boundary :=
  ⟨⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_4 : row (⟨4,by decide⟩ : BaseId)=boundary4 := rfl

private theorem history0 : parentHistory (⟨1669,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1669,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1669,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨99,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1669,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary99 :=
  observation_of_lookups _ _ _ _ history1 boundary_99

private theorem history2 : parentHistory (⟨1669,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨123,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1669,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary123 :=
  observation_of_lookups _ _ _ _ history2 boundary_123

private theorem history3 : parentHistory (⟨1669,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨151,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1669,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary151 :=
  observation_of_lookups _ _ _ _ history3 boundary_151

private theorem history4 : parentHistory (⟨1669,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨4,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1669,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary4 :=
  observation_of_lookups _ _ _ _ history4 boundary_4

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary99) (boundaryObservation boundary123) (boundaryObservation boundary151) (boundaryObservation boundary4)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1669 : RawSeedAt 1669 := by
  change RawSeedCertificate (⟨1669,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1669,by decide⟩ : ParentId) (⟨1669,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary99) (boundaryObservation boundary123) (boundaryObservation boundary151) (boundaryObservation boundary4)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1669

namespace Seed1670

private theorem seed_lookup : canonicalSeed (⟨1670,by decide⟩ : ParentId)=(⟨1670,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1670,by decide⟩ : ProductId)=(⟨1670,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary99 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary151 : Boundary :=
  ⟨⟨5,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_151 : row (⟨151,by decide⟩ : BaseId)=boundary151 := rfl

private def boundary5 : Boundary :=
  ⟨⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_5 : row (⟨5,by decide⟩ : BaseId)=boundary5 := rfl

private theorem history0 : parentHistory (⟨1670,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1670,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1670,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨99,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1670,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary99 :=
  observation_of_lookups _ _ _ _ history1 boundary_99

private theorem history2 : parentHistory (⟨1670,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨123,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1670,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary123 :=
  observation_of_lookups _ _ _ _ history2 boundary_123

private theorem history3 : parentHistory (⟨1670,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨151,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1670,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary151 :=
  observation_of_lookups _ _ _ _ history3 boundary_151

private theorem history4 : parentHistory (⟨1670,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨5,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1670,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary5 :=
  observation_of_lookups _ _ _ _ history4 boundary_5

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary99) (boundaryObservation boundary123) (boundaryObservation boundary151) (boundaryObservation boundary5)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1670 : RawSeedAt 1670 := by
  change RawSeedCertificate (⟨1670,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1670,by decide⟩ : ParentId) (⟨1670,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary99) (boundaryObservation boundary123) (boundaryObservation boundary151) (boundaryObservation boundary5)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1670

namespace Seed1671

private theorem seed_lookup : canonicalSeed (⟨1671,by decide⟩ : ParentId)=(⟨1671,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1671,by decide⟩ : ProductId)=(⟨1671,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary102 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary154 : Boundary :=
  ⟨⟨5,by decide⟩,⟨12,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_154 : row (⟨154,by decide⟩ : BaseId)=boundary154 := rfl

private def boundary14 : Boundary :=
  ⟨⟨0,by decide⟩,⟨6,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_14 : row (⟨14,by decide⟩ : BaseId)=boundary14 := rfl

private theorem history0 : parentHistory (⟨1671,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1671,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1671,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1671,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history1 boundary_102

private theorem history2 : parentHistory (⟨1671,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨129,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1671,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary129 :=
  observation_of_lookups _ _ _ _ history2 boundary_129

private theorem history3 : parentHistory (⟨1671,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨154,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1671,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary154 :=
  observation_of_lookups _ _ _ _ history3 boundary_154

private theorem history4 : parentHistory (⟨1671,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨14,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1671,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary14 :=
  observation_of_lookups _ _ _ _ history4 boundary_14

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary154) (boundaryObservation boundary14)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1671 : RawSeedAt 1671 := by
  change RawSeedCertificate (⟨1671,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1671,by decide⟩ : ParentId) (⟨1671,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary154) (boundaryObservation boundary14)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1671

namespace Seed1672

private theorem seed_lookup : canonicalSeed (⟨1672,by decide⟩ : ParentId)=(⟨1672,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1672,by decide⟩ : ProductId)=(⟨1672,by decide⟩,⟨1,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary102 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary155 : Boundary :=
  ⟨⟨5,by decide⟩,⟨13,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_155 : row (⟨155,by decide⟩ : BaseId)=boundary155 := rfl

private def boundary17 : Boundary :=
  ⟨⟨0,by decide⟩,⟨8,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_17 : row (⟨17,by decide⟩ : BaseId)=boundary17 := rfl

private theorem history0 : parentHistory (⟨1672,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1672,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1672,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1672,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history1 boundary_102

private theorem history2 : parentHistory (⟨1672,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨129,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1672,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary129 :=
  observation_of_lookups _ _ _ _ history2 boundary_129

private theorem history3 : parentHistory (⟨1672,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨155,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1672,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary155 :=
  observation_of_lookups _ _ _ _ history3 boundary_155

private theorem history4 : parentHistory (⟨1672,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨17,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1672,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary17 :=
  observation_of_lookups _ _ _ _ history4 boundary_17

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary155) (boundaryObservation boundary17)=(⟨1,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1672 : RawSeedAt 1672 := by
  change RawSeedCertificate (⟨1672,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1672,by decide⟩ : ParentId) (⟨1672,by decide⟩ : ProductId) (⟨1,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary155) (boundaryObservation boundary17)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1672

namespace Seed1673

private theorem seed_lookup : canonicalSeed (⟨1673,by decide⟩ : ParentId)=(⟨1673,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1673,by decide⟩ : ProductId)=(⟨1673,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary102 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary156 : Boundary :=
  ⟨⟨5,by decide⟩,⟨14,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_156 : row (⟨156,by decide⟩ : BaseId)=boundary156 := rfl

private def boundary18 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_18 : row (⟨18,by decide⟩ : BaseId)=boundary18 := rfl

private theorem history0 : parentHistory (⟨1673,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1673,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1673,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1673,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history1 boundary_102

private theorem history2 : parentHistory (⟨1673,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨129,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1673,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary129 :=
  observation_of_lookups _ _ _ _ history2 boundary_129

private theorem history3 : parentHistory (⟨1673,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨156,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1673,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary156 :=
  observation_of_lookups _ _ _ _ history3 boundary_156

private theorem history4 : parentHistory (⟨1673,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨18,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1673,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary18 :=
  observation_of_lookups _ _ _ _ history4 boundary_18

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary156) (boundaryObservation boundary18)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1673 : RawSeedAt 1673 := by
  change RawSeedCertificate (⟨1673,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1673,by decide⟩ : ParentId) (⟨1673,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary156) (boundaryObservation boundary18)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1673

namespace Seed1674

private theorem seed_lookup : canonicalSeed (⟨1674,by decide⟩ : ParentId)=(⟨1674,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1674,by decide⟩ : ProductId)=(⟨1674,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary136 : Boundary :=
  ⟨⟨5,by decide⟩,⟨1,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_136 : row (⟨136,by decide⟩ : BaseId)=boundary136 := rfl

private def boundary10 : Boundary :=
  ⟨⟨0,by decide⟩,⟨4,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_10 : row (⟨10,by decide⟩ : BaseId)=boundary10 := rfl

private theorem history0 : parentHistory (⟨1674,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1674,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1674,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1674,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1674,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1674,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1674,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨136,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1674,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary136 :=
  observation_of_lookups _ _ _ _ history3 boundary_136

private theorem history4 : parentHistory (⟨1674,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨10,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1674,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary10 :=
  observation_of_lookups _ _ _ _ history4 boundary_10

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary10)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1674 : RawSeedAt 1674 := by
  change RawSeedCertificate (⟨1674,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1674,by decide⟩ : ParentId) (⟨1674,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary10)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1674

namespace Seed1675

private theorem seed_lookup : canonicalSeed (⟨1675,by decide⟩ : ParentId)=(⟨1675,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1675,by decide⟩ : ProductId)=(⟨1675,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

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

private theorem history0 : parentHistory (⟨1675,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1675,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1675,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1675,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1675,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1675,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1675,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨136,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1675,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary136 :=
  observation_of_lookups _ _ _ _ history3 boundary_136

private theorem history4 : parentHistory (⟨1675,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨11,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1675,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary11 :=
  observation_of_lookups _ _ _ _ history4 boundary_11

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary11)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1675 : RawSeedAt 1675 := by
  change RawSeedCertificate (⟨1675,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1675,by decide⟩ : ParentId) (⟨1675,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary11)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1675

namespace Seed1676

private theorem seed_lookup : canonicalSeed (⟨1676,by decide⟩ : ParentId)=(⟨1676,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1676,by decide⟩ : ProductId)=(⟨1676,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary137 : Boundary :=
  ⟨⟨5,by decide⟩,⟨2,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_137 : row (⟨137,by decide⟩ : BaseId)=boundary137 := rfl

private def boundary15 : Boundary :=
  ⟨⟨0,by decide⟩,⟨6,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_15 : row (⟨15,by decide⟩ : BaseId)=boundary15 := rfl

private theorem history0 : parentHistory (⟨1676,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1676,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1676,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1676,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1676,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1676,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1676,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨137,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1676,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary137 :=
  observation_of_lookups _ _ _ _ history3 boundary_137

private theorem history4 : parentHistory (⟨1676,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨15,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1676,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary15 :=
  observation_of_lookups _ _ _ _ history4 boundary_15

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary15)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1676 : RawSeedAt 1676 := by
  change RawSeedCertificate (⟨1676,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1676,by decide⟩ : ParentId) (⟨1676,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary15)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1676

namespace Seed1677

private theorem seed_lookup : canonicalSeed (⟨1677,by decide⟩ : ParentId)=(⟨1677,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1677,by decide⟩ : ProductId)=(⟨1677,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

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

private theorem history0 : parentHistory (⟨1677,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1677,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1677,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1677,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1677,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1677,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1677,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨137,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1677,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary137 :=
  observation_of_lookups _ _ _ _ history3 boundary_137

private theorem history4 : parentHistory (⟨1677,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨16,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1677,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary16 :=
  observation_of_lookups _ _ _ _ history4 boundary_16

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary16)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1677 : RawSeedAt 1677 := by
  change RawSeedCertificate (⟨1677,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1677,by decide⟩ : ParentId) (⟨1677,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary16)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1677

namespace Seed1678

private theorem seed_lookup : canonicalSeed (⟨1678,by decide⟩ : ParentId)=(⟨1678,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1678,by decide⟩ : ProductId)=(⟨1678,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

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

private theorem history0 : parentHistory (⟨1678,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1678,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1678,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1678,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1678,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1678,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1678,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨138,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1678,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary138 :=
  observation_of_lookups _ _ _ _ history3 boundary_138

private theorem history4 : parentHistory (⟨1678,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1678,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history4 boundary_20

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1678 : RawSeedAt 1678 := by
  change RawSeedCertificate (⟨1678,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1678,by decide⟩ : ParentId) (⟨1678,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1678

namespace Seed1679

private theorem seed_lookup : canonicalSeed (⟨1679,by decide⟩ : ParentId)=(⟨1679,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1679,by decide⟩ : ProductId)=(⟨1679,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary140 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_140 : row (⟨140,by decide⟩ : BaseId)=boundary140 := rfl

private def boundary23 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_23 : row (⟨23,by decide⟩ : BaseId)=boundary23 := rfl

private theorem history0 : parentHistory (⟨1679,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1679,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1679,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1679,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1679,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1679,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1679,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨140,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1679,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary140 :=
  observation_of_lookups _ _ _ _ history3 boundary_140

private theorem history4 : parentHistory (⟨1679,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨23,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1679,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary23 :=
  observation_of_lookups _ _ _ _ history4 boundary_23

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary23)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1679 : RawSeedAt 1679 := by
  change RawSeedCertificate (⟨1679,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1679,by decide⟩ : ParentId) (⟨1679,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary23)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1679

theorem certified : SeedBlock 104 := by
  change ∀ i : Fin 16, RawSeedAt (1664+i.val)
  exact Fin.cases (Seed1664.seed_at_1664)
    (Fin.cases (Seed1665.seed_at_1665)
    (Fin.cases (Seed1666.seed_at_1666)
    (Fin.cases (Seed1667.seed_at_1667)
    (Fin.cases (Seed1668.seed_at_1668)
    (Fin.cases (Seed1669.seed_at_1669)
    (Fin.cases (Seed1670.seed_at_1670)
    (Fin.cases (Seed1671.seed_at_1671)
    (Fin.cases (Seed1672.seed_at_1672)
    (Fin.cases (Seed1673.seed_at_1673)
    (Fin.cases (Seed1674.seed_at_1674)
    (Fin.cases (Seed1675.seed_at_1675)
    (Fin.cases (Seed1676.seed_at_1676)
    (Fin.cases (Seed1677.seed_at_1677)
    (Fin.cases (Seed1678.seed_at_1678)
    (Fin.cases (Seed1679.seed_at_1679)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block104.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block104

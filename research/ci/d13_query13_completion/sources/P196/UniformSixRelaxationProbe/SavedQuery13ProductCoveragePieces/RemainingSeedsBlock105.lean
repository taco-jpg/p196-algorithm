import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block105

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed1680

private theorem seed_lookup : canonicalSeed (⟨1680,by decide⟩ : ParentId)=(⟨1680,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1680,by decide⟩ : ProductId)=(⟨1680,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary24 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_24 : row (⟨24,by decide⟩ : BaseId)=boundary24 := rfl

private theorem history0 : parentHistory (⟨1680,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1680,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1680,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1680,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1680,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1680,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1680,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨140,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1680,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary140 :=
  observation_of_lookups _ _ _ _ history3 boundary_140

private theorem history4 : parentHistory (⟨1680,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨24,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1680,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary24 :=
  observation_of_lookups _ _ _ _ history4 boundary_24

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary24)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1680 : RawSeedAt 1680 := by
  change RawSeedCertificate (⟨1680,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1680,by decide⟩ : ParentId) (⟨1680,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary24)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1680

namespace Seed1681

private theorem seed_lookup : canonicalSeed (⟨1681,by decide⟩ : ParentId)=(⟨1681,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1681,by decide⟩ : ProductId)=(⟨1681,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary142 : Boundary :=
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_142 : row (⟨142,by decide⟩ : BaseId)=boundary142 := rfl

private def boundary27 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_27 : row (⟨27,by decide⟩ : BaseId)=boundary27 := rfl

private theorem history0 : parentHistory (⟨1681,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1681,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1681,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1681,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1681,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1681,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1681,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1681,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history3 boundary_142

private theorem history4 : parentHistory (⟨1681,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨27,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1681,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary27 :=
  observation_of_lookups _ _ _ _ history4 boundary_27

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary27)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1681 : RawSeedAt 1681 := by
  change RawSeedCertificate (⟨1681,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1681,by decide⟩ : ParentId) (⟨1681,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary27)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1681

namespace Seed1682

private theorem seed_lookup : canonicalSeed (⟨1682,by decide⟩ : ParentId)=(⟨1682,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1682,by decide⟩ : ProductId)=(⟨1682,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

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

private theorem history0 : parentHistory (⟨1682,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1682,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1682,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1682,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1682,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1682,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1682,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1682,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history3 boundary_142

private theorem history4 : parentHistory (⟨1682,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨28,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1682,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary28 :=
  observation_of_lookups _ _ _ _ history4 boundary_28

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1682 : RawSeedAt 1682 := by
  change RawSeedCertificate (⟨1682,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1682,by decide⟩ : ParentId) (⟨1682,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1682

namespace Seed1683

private theorem seed_lookup : canonicalSeed (⟨1683,by decide⟩ : ParentId)=(⟨1683,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1683,by decide⟩ : ProductId)=(⟨1683,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary145 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_145 : row (⟨145,by decide⟩ : BaseId)=boundary145 := rfl

private def boundary33 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_33 : row (⟨33,by decide⟩ : BaseId)=boundary33 := rfl

private theorem history0 : parentHistory (⟨1683,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1683,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1683,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1683,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1683,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1683,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1683,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨145,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1683,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary145 :=
  observation_of_lookups _ _ _ _ history3 boundary_145

private theorem history4 : parentHistory (⟨1683,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨33,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1683,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary33 :=
  observation_of_lookups _ _ _ _ history4 boundary_33

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary33)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1683 : RawSeedAt 1683 := by
  change RawSeedCertificate (⟨1683,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1683,by decide⟩ : ParentId) (⟨1683,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary33)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1683

namespace Seed1684

private theorem seed_lookup : canonicalSeed (⟨1684,by decide⟩ : ParentId)=(⟨1684,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1684,by decide⟩ : ProductId)=(⟨1684,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary145 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_145 : row (⟨145,by decide⟩ : BaseId)=boundary145 := rfl

private def boundary34 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_34 : row (⟨34,by decide⟩ : BaseId)=boundary34 := rfl

private theorem history0 : parentHistory (⟨1684,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1684,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1684,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1684,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1684,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1684,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1684,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨145,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1684,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary145 :=
  observation_of_lookups _ _ _ _ history3 boundary_145

private theorem history4 : parentHistory (⟨1684,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨34,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1684,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary34 :=
  observation_of_lookups _ _ _ _ history4 boundary_34

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary34)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1684 : RawSeedAt 1684 := by
  change RawSeedCertificate (⟨1684,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1684,by decide⟩ : ParentId) (⟨1684,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary34)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1684

namespace Seed1685

private theorem seed_lookup : canonicalSeed (⟨1685,by decide⟩ : ParentId)=(⟨1685,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1685,by decide⟩ : ProductId)=(⟨1685,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary83 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_83 : row (⟨83,by decide⟩ : BaseId)=boundary83 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary149 : Boundary :=
  ⟨⟨5,by decide⟩,⟨9,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_149 : row (⟨149,by decide⟩ : BaseId)=boundary149 := rfl

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

private theorem history0 : parentHistory (⟨1685,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨83,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1685,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary83 :=
  observation_of_lookups _ _ _ _ history0 boundary_83

private theorem history1 : parentHistory (⟨1685,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1685,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1685,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1685,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1685,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨149,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1685,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary149 :=
  observation_of_lookups _ _ _ _ history3 boundary_149

private theorem history4 : parentHistory (⟨1685,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1685,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history4 boundary_20

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary149) (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1685 : RawSeedAt 1685 := by
  change RawSeedCertificate (⟨1685,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1685,by decide⟩ : ParentId) (⟨1685,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary83) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary149) (boundaryObservation boundary20)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1685

namespace Seed1686

private theorem seed_lookup : canonicalSeed (⟨1686,by decide⟩ : ParentId)=(⟨1686,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1686,by decide⟩ : ProductId)=(⟨1686,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary135 : Boundary :=
  ⟨⟨5,by decide⟩,⟨0,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_135 : row (⟨135,by decide⟩ : BaseId)=boundary135 := rfl

private def boundary6 : Boundary :=
  ⟨⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_6 : row (⟨6,by decide⟩ : BaseId)=boundary6 := rfl

private theorem history0 : parentHistory (⟨1686,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1686,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1686,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1686,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1686,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1686,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1686,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨135,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1686,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary135 :=
  observation_of_lookups _ _ _ _ history3 boundary_135

private theorem history4 : parentHistory (⟨1686,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨6,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1686,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary6 :=
  observation_of_lookups _ _ _ _ history4 boundary_6

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary135) (boundaryObservation boundary6)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1686 : RawSeedAt 1686 := by
  change RawSeedCertificate (⟨1686,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1686,by decide⟩ : ParentId) (⟨1686,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary135) (boundaryObservation boundary6)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1686

namespace Seed1687

private theorem seed_lookup : canonicalSeed (⟨1687,by decide⟩ : ParentId)=(⟨1687,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1687,by decide⟩ : ProductId)=(⟨1687,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary135 : Boundary :=
  ⟨⟨5,by decide⟩,⟨0,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_135 : row (⟨135,by decide⟩ : BaseId)=boundary135 := rfl

private def boundary7 : Boundary :=
  ⟨⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_7 : row (⟨7,by decide⟩ : BaseId)=boundary7 := rfl

private theorem history0 : parentHistory (⟨1687,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1687,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1687,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1687,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1687,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1687,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1687,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨135,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1687,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary135 :=
  observation_of_lookups _ _ _ _ history3 boundary_135

private theorem history4 : parentHistory (⟨1687,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨7,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1687,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary7 :=
  observation_of_lookups _ _ _ _ history4 boundary_7

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary135) (boundaryObservation boundary7)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1687 : RawSeedAt 1687 := by
  change RawSeedCertificate (⟨1687,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1687,by decide⟩ : ParentId) (⟨1687,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary135) (boundaryObservation boundary7)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1687

namespace Seed1688

private theorem seed_lookup : canonicalSeed (⟨1688,by decide⟩ : ParentId)=(⟨1688,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1688,by decide⟩ : ProductId)=(⟨1688,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary136 : Boundary :=
  ⟨⟨5,by decide⟩,⟨1,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_136 : row (⟨136,by decide⟩ : BaseId)=boundary136 := rfl

private def boundary10 : Boundary :=
  ⟨⟨0,by decide⟩,⟨4,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_10 : row (⟨10,by decide⟩ : BaseId)=boundary10 := rfl

private theorem history0 : parentHistory (⟨1688,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1688,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1688,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1688,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1688,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1688,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1688,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨136,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1688,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary136 :=
  observation_of_lookups _ _ _ _ history3 boundary_136

private theorem history4 : parentHistory (⟨1688,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨10,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1688,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary10 :=
  observation_of_lookups _ _ _ _ history4 boundary_10

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary10)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1688 : RawSeedAt 1688 := by
  change RawSeedCertificate (⟨1688,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1688,by decide⟩ : ParentId) (⟨1688,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary10)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1688

namespace Seed1689

private theorem seed_lookup : canonicalSeed (⟨1689,by decide⟩ : ParentId)=(⟨1689,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1689,by decide⟩ : ProductId)=(⟨1689,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary136 : Boundary :=
  ⟨⟨5,by decide⟩,⟨1,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_136 : row (⟨136,by decide⟩ : BaseId)=boundary136 := rfl

private def boundary11 : Boundary :=
  ⟨⟨0,by decide⟩,⟨4,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_11 : row (⟨11,by decide⟩ : BaseId)=boundary11 := rfl

private theorem history0 : parentHistory (⟨1689,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1689,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1689,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1689,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1689,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1689,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1689,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨136,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1689,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary136 :=
  observation_of_lookups _ _ _ _ history3 boundary_136

private theorem history4 : parentHistory (⟨1689,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨11,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1689,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary11 :=
  observation_of_lookups _ _ _ _ history4 boundary_11

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary11)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1689 : RawSeedAt 1689 := by
  change RawSeedCertificate (⟨1689,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1689,by decide⟩ : ParentId) (⟨1689,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary11)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1689

namespace Seed1690

private theorem seed_lookup : canonicalSeed (⟨1690,by decide⟩ : ParentId)=(⟨1690,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1690,by decide⟩ : ProductId)=(⟨1690,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary137 : Boundary :=
  ⟨⟨5,by decide⟩,⟨2,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_137 : row (⟨137,by decide⟩ : BaseId)=boundary137 := rfl

private def boundary15 : Boundary :=
  ⟨⟨0,by decide⟩,⟨6,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_15 : row (⟨15,by decide⟩ : BaseId)=boundary15 := rfl

private theorem history0 : parentHistory (⟨1690,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1690,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1690,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1690,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1690,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1690,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1690,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨137,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1690,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary137 :=
  observation_of_lookups _ _ _ _ history3 boundary_137

private theorem history4 : parentHistory (⟨1690,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨15,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1690,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary15 :=
  observation_of_lookups _ _ _ _ history4 boundary_15

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary15)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1690 : RawSeedAt 1690 := by
  change RawSeedCertificate (⟨1690,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1690,by decide⟩ : ParentId) (⟨1690,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary15)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1690

namespace Seed1691

private theorem seed_lookup : canonicalSeed (⟨1691,by decide⟩ : ParentId)=(⟨1691,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1691,by decide⟩ : ProductId)=(⟨1691,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary137 : Boundary :=
  ⟨⟨5,by decide⟩,⟨2,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_137 : row (⟨137,by decide⟩ : BaseId)=boundary137 := rfl

private def boundary16 : Boundary :=
  ⟨⟨0,by decide⟩,⟨6,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_16 : row (⟨16,by decide⟩ : BaseId)=boundary16 := rfl

private theorem history0 : parentHistory (⟨1691,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1691,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1691,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1691,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1691,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1691,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1691,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨137,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1691,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary137 :=
  observation_of_lookups _ _ _ _ history3 boundary_137

private theorem history4 : parentHistory (⟨1691,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨16,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1691,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary16 :=
  observation_of_lookups _ _ _ _ history4 boundary_16

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary16)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1691 : RawSeedAt 1691 := by
  change RawSeedCertificate (⟨1691,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1691,by decide⟩ : ParentId) (⟨1691,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary16)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1691

namespace Seed1692

private theorem seed_lookup : canonicalSeed (⟨1692,by decide⟩ : ParentId)=(⟨1692,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1692,by decide⟩ : ProductId)=(⟨1692,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary138 : Boundary :=
  ⟨⟨5,by decide⟩,⟨4,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_138 : row (⟨138,by decide⟩ : BaseId)=boundary138 := rfl

private def boundary20 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_20 : row (⟨20,by decide⟩ : BaseId)=boundary20 := rfl

private theorem history0 : parentHistory (⟨1692,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1692,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1692,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1692,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1692,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1692,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1692,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨138,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1692,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary138 :=
  observation_of_lookups _ _ _ _ history3 boundary_138

private theorem history4 : parentHistory (⟨1692,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1692,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history4 boundary_20

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1692 : RawSeedAt 1692 := by
  change RawSeedCertificate (⟨1692,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1692,by decide⟩ : ParentId) (⟨1692,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1692

namespace Seed1693

private theorem seed_lookup : canonicalSeed (⟨1693,by decide⟩ : ParentId)=(⟨1693,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1693,by decide⟩ : ProductId)=(⟨1693,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary140 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_140 : row (⟨140,by decide⟩ : BaseId)=boundary140 := rfl

private def boundary23 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_23 : row (⟨23,by decide⟩ : BaseId)=boundary23 := rfl

private theorem history0 : parentHistory (⟨1693,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1693,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1693,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1693,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1693,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1693,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1693,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨140,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1693,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary140 :=
  observation_of_lookups _ _ _ _ history3 boundary_140

private theorem history4 : parentHistory (⟨1693,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨23,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1693,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary23 :=
  observation_of_lookups _ _ _ _ history4 boundary_23

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary23)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1693 : RawSeedAt 1693 := by
  change RawSeedCertificate (⟨1693,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1693,by decide⟩ : ParentId) (⟨1693,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary23)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1693

namespace Seed1694

private theorem seed_lookup : canonicalSeed (⟨1694,by decide⟩ : ParentId)=(⟨1694,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1694,by decide⟩ : ProductId)=(⟨1694,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary140 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_140 : row (⟨140,by decide⟩ : BaseId)=boundary140 := rfl

private def boundary24 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_24 : row (⟨24,by decide⟩ : BaseId)=boundary24 := rfl

private theorem history0 : parentHistory (⟨1694,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1694,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1694,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1694,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1694,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1694,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1694,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨140,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1694,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary140 :=
  observation_of_lookups _ _ _ _ history3 boundary_140

private theorem history4 : parentHistory (⟨1694,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨24,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1694,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary24 :=
  observation_of_lookups _ _ _ _ history4 boundary_24

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary24)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1694 : RawSeedAt 1694 := by
  change RawSeedCertificate (⟨1694,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1694,by decide⟩ : ParentId) (⟨1694,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary24)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1694

namespace Seed1695

private theorem seed_lookup : canonicalSeed (⟨1695,by decide⟩ : ParentId)=(⟨1695,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1695,by decide⟩ : ProductId)=(⟨1695,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

private def boundary95 : Boundary :=
  ⟨⟨3,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_95 : row (⟨95,by decide⟩ : BaseId)=boundary95 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary142 : Boundary :=
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_142 : row (⟨142,by decide⟩ : BaseId)=boundary142 := rfl

private def boundary27 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_27 : row (⟨27,by decide⟩ : BaseId)=boundary27 := rfl

private theorem history0 : parentHistory (⟨1695,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1695,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1695,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1695,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1695,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1695,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1695,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1695,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history3 boundary_142

private theorem history4 : parentHistory (⟨1695,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨27,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1695,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary27 :=
  observation_of_lookups _ _ _ _ history4 boundary_27

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary27)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1695 : RawSeedAt 1695 := by
  change RawSeedCertificate (⟨1695,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1695,by decide⟩ : ParentId) (⟨1695,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary27)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1695

theorem certified : SeedBlock 105 := by
  change ∀ i : Fin 16, RawSeedAt (1680+i.val)
  exact Fin.cases (Seed1680.seed_at_1680)
    (Fin.cases (Seed1681.seed_at_1681)
    (Fin.cases (Seed1682.seed_at_1682)
    (Fin.cases (Seed1683.seed_at_1683)
    (Fin.cases (Seed1684.seed_at_1684)
    (Fin.cases (Seed1685.seed_at_1685)
    (Fin.cases (Seed1686.seed_at_1686)
    (Fin.cases (Seed1687.seed_at_1687)
    (Fin.cases (Seed1688.seed_at_1688)
    (Fin.cases (Seed1689.seed_at_1689)
    (Fin.cases (Seed1690.seed_at_1690)
    (Fin.cases (Seed1691.seed_at_1691)
    (Fin.cases (Seed1692.seed_at_1692)
    (Fin.cases (Seed1693.seed_at_1693)
    (Fin.cases (Seed1694.seed_at_1694)
    (Fin.cases (Seed1695.seed_at_1695)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block105.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block105

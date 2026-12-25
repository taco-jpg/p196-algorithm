import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block106

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed1696

private theorem seed_lookup : canonicalSeed (⟨1696,by decide⟩ : ParentId)=(⟨1696,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1696,by decide⟩ : ProductId)=(⟨1696,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary28 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_28 : row (⟨28,by decide⟩ : BaseId)=boundary28 := rfl

private theorem history0 : parentHistory (⟨1696,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1696,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1696,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1696,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1696,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1696,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1696,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1696,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history3 boundary_142

private theorem history4 : parentHistory (⟨1696,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨28,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1696,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary28 :=
  observation_of_lookups _ _ _ _ history4 boundary_28

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1696 : RawSeedAt 1696 := by
  change RawSeedCertificate (⟨1696,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1696,by decide⟩ : ParentId) (⟨1696,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1696

namespace Seed1697

private theorem seed_lookup : canonicalSeed (⟨1697,by decide⟩ : ParentId)=(⟨1697,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1697,by decide⟩ : ProductId)=(⟨1697,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1697,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1697,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1697,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1697,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1697,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1697,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1697,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨145,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1697,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary145 :=
  observation_of_lookups _ _ _ _ history3 boundary_145

private theorem history4 : parentHistory (⟨1697,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨33,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1697,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary33 :=
  observation_of_lookups _ _ _ _ history4 boundary_33

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary33)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1697 : RawSeedAt 1697 := by
  change RawSeedCertificate (⟨1697,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1697,by decide⟩ : ParentId) (⟨1697,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary33)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1697

namespace Seed1698

private theorem seed_lookup : canonicalSeed (⟨1698,by decide⟩ : ParentId)=(⟨1698,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1698,by decide⟩ : ProductId)=(⟨1698,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1698,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1698,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1698,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1698,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1698,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1698,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1698,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨145,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1698,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary145 :=
  observation_of_lookups _ _ _ _ history3 boundary_145

private theorem history4 : parentHistory (⟨1698,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨34,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1698,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary34 :=
  observation_of_lookups _ _ _ _ history4 boundary_34

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary34)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1698 : RawSeedAt 1698 := by
  change RawSeedCertificate (⟨1698,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1698,by decide⟩ : ParentId) (⟨1698,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary34)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1698

namespace Seed1699

private theorem seed_lookup : canonicalSeed (⟨1699,by decide⟩ : ParentId)=(⟨1699,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1699,by decide⟩ : ProductId)=(⟨1699,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1699,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1699,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1699,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨95,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1699,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary95 :=
  observation_of_lookups _ _ _ _ history1 boundary_95

private theorem history2 : parentHistory (⟨1699,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1699,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1699,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨149,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1699,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary149 :=
  observation_of_lookups _ _ _ _ history3 boundary_149

private theorem history4 : parentHistory (⟨1699,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1699,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history4 boundary_20

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary149) (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1699 : RawSeedAt 1699 := by
  change RawSeedCertificate (⟨1699,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1699,by decide⟩ : ParentId) (⟨1699,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary95) (boundaryObservation boundary119) (boundaryObservation boundary149) (boundaryObservation boundary20)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1699

namespace Seed1700

private theorem seed_lookup : canonicalSeed (⟨1700,by decide⟩ : ParentId)=(⟨1700,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1700,by decide⟩ : ProductId)=(⟨1700,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1700,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1700,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1700,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1700,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history1 boundary_102

private theorem history2 : parentHistory (⟨1700,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨129,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1700,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary129 :=
  observation_of_lookups _ _ _ _ history2 boundary_129

private theorem history3 : parentHistory (⟨1700,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨154,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1700,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary154 :=
  observation_of_lookups _ _ _ _ history3 boundary_154

private theorem history4 : parentHistory (⟨1700,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨14,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1700,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary14 :=
  observation_of_lookups _ _ _ _ history4 boundary_14

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary154) (boundaryObservation boundary14)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1700 : RawSeedAt 1700 := by
  change RawSeedCertificate (⟨1700,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1700,by decide⟩ : ParentId) (⟨1700,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary154) (boundaryObservation boundary14)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1700

namespace Seed1701

private theorem seed_lookup : canonicalSeed (⟨1701,by decide⟩ : ParentId)=(⟨1701,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1701,by decide⟩ : ProductId)=(⟨1701,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1701,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1701,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1701,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1701,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1701,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1701,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1701,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨135,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1701,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary135 :=
  observation_of_lookups _ _ _ _ history3 boundary_135

private theorem history4 : parentHistory (⟨1701,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨6,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1701,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary6 :=
  observation_of_lookups _ _ _ _ history4 boundary_6

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary135) (boundaryObservation boundary6)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1701 : RawSeedAt 1701 := by
  change RawSeedCertificate (⟨1701,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1701,by decide⟩ : ParentId) (⟨1701,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary135) (boundaryObservation boundary6)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1701

namespace Seed1702

private theorem seed_lookup : canonicalSeed (⟨1702,by decide⟩ : ParentId)=(⟨1702,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1702,by decide⟩ : ProductId)=(⟨1702,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary135 : Boundary :=
  ⟨⟨5,by decide⟩,⟨0,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_135 : row (⟨135,by decide⟩ : BaseId)=boundary135 := rfl

private def boundary7 : Boundary :=
  ⟨⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_7 : row (⟨7,by decide⟩ : BaseId)=boundary7 := rfl

private theorem history0 : parentHistory (⟨1702,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1702,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1702,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1702,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1702,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1702,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1702,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨135,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1702,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary135 :=
  observation_of_lookups _ _ _ _ history3 boundary_135

private theorem history4 : parentHistory (⟨1702,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨7,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1702,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary7 :=
  observation_of_lookups _ _ _ _ history4 boundary_7

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary135) (boundaryObservation boundary7)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1702 : RawSeedAt 1702 := by
  change RawSeedCertificate (⟨1702,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1702,by decide⟩ : ParentId) (⟨1702,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary135) (boundaryObservation boundary7)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1702

namespace Seed1703

private theorem seed_lookup : canonicalSeed (⟨1703,by decide⟩ : ParentId)=(⟨1703,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1703,by decide⟩ : ProductId)=(⟨1703,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1703,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1703,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1703,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1703,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1703,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1703,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1703,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨136,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1703,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary136 :=
  observation_of_lookups _ _ _ _ history3 boundary_136

private theorem history4 : parentHistory (⟨1703,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨10,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1703,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary10 :=
  observation_of_lookups _ _ _ _ history4 boundary_10

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary10)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1703 : RawSeedAt 1703 := by
  change RawSeedCertificate (⟨1703,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1703,by decide⟩ : ParentId) (⟨1703,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary10)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1703

namespace Seed1704

private theorem seed_lookup : canonicalSeed (⟨1704,by decide⟩ : ParentId)=(⟨1704,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1704,by decide⟩ : ProductId)=(⟨1704,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1704,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1704,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1704,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1704,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1704,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1704,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1704,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨136,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1704,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary136 :=
  observation_of_lookups _ _ _ _ history3 boundary_136

private theorem history4 : parentHistory (⟨1704,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨11,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1704,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary11 :=
  observation_of_lookups _ _ _ _ history4 boundary_11

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary11)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1704 : RawSeedAt 1704 := by
  change RawSeedCertificate (⟨1704,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1704,by decide⟩ : ParentId) (⟨1704,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136) (boundaryObservation boundary11)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1704

namespace Seed1705

private theorem seed_lookup : canonicalSeed (⟨1705,by decide⟩ : ParentId)=(⟨1705,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1705,by decide⟩ : ProductId)=(⟨1705,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1705,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1705,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1705,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1705,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1705,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1705,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1705,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨137,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1705,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary137 :=
  observation_of_lookups _ _ _ _ history3 boundary_137

private theorem history4 : parentHistory (⟨1705,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨15,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1705,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary15 :=
  observation_of_lookups _ _ _ _ history4 boundary_15

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary15)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1705 : RawSeedAt 1705 := by
  change RawSeedCertificate (⟨1705,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1705,by decide⟩ : ParentId) (⟨1705,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary15)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1705

namespace Seed1706

private theorem seed_lookup : canonicalSeed (⟨1706,by decide⟩ : ParentId)=(⟨1706,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1706,by decide⟩ : ProductId)=(⟨1706,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1706,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1706,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1706,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1706,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1706,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1706,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1706,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨137,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1706,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary137 :=
  observation_of_lookups _ _ _ _ history3 boundary_137

private theorem history4 : parentHistory (⟨1706,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨16,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1706,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary16 :=
  observation_of_lookups _ _ _ _ history4 boundary_16

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary16)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1706 : RawSeedAt 1706 := by
  change RawSeedCertificate (⟨1706,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1706,by decide⟩ : ParentId) (⟨1706,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137) (boundaryObservation boundary16)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1706

namespace Seed1707

private theorem seed_lookup : canonicalSeed (⟨1707,by decide⟩ : ParentId)=(⟨1707,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1707,by decide⟩ : ProductId)=(⟨1707,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1707,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1707,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1707,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1707,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1707,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1707,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1707,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨138,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1707,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary138 :=
  observation_of_lookups _ _ _ _ history3 boundary_138

private theorem history4 : parentHistory (⟨1707,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1707,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history4 boundary_20

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1707 : RawSeedAt 1707 := by
  change RawSeedCertificate (⟨1707,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1707,by decide⟩ : ParentId) (⟨1707,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138) (boundaryObservation boundary20)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1707

namespace Seed1708

private theorem seed_lookup : canonicalSeed (⟨1708,by decide⟩ : ParentId)=(⟨1708,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1708,by decide⟩ : ProductId)=(⟨1708,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1708,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1708,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1708,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1708,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1708,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1708,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1708,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨140,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1708,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary140 :=
  observation_of_lookups _ _ _ _ history3 boundary_140

private theorem history4 : parentHistory (⟨1708,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨23,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1708,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary23 :=
  observation_of_lookups _ _ _ _ history4 boundary_23

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary23)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1708 : RawSeedAt 1708 := by
  change RawSeedCertificate (⟨1708,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1708,by decide⟩ : ParentId) (⟨1708,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary23)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1708

namespace Seed1709

private theorem seed_lookup : canonicalSeed (⟨1709,by decide⟩ : ParentId)=(⟨1709,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1709,by decide⟩ : ProductId)=(⟨1709,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1709,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1709,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1709,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1709,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1709,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1709,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1709,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨140,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1709,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary140 :=
  observation_of_lookups _ _ _ _ history3 boundary_140

private theorem history4 : parentHistory (⟨1709,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨24,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1709,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary24 :=
  observation_of_lookups _ _ _ _ history4 boundary_24

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary24)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1709 : RawSeedAt 1709 := by
  change RawSeedCertificate (⟨1709,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1709,by decide⟩ : ParentId) (⟨1709,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140) (boundaryObservation boundary24)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1709

namespace Seed1710

private theorem seed_lookup : canonicalSeed (⟨1710,by decide⟩ : ParentId)=(⟨1710,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1710,by decide⟩ : ProductId)=(⟨1710,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1710,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1710,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1710,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1710,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1710,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1710,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1710,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1710,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history3 boundary_142

private theorem history4 : parentHistory (⟨1710,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨27,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1710,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary27 :=
  observation_of_lookups _ _ _ _ history4 boundary_27

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary27)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1710 : RawSeedAt 1710 := by
  change RawSeedCertificate (⟨1710,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1710,by decide⟩ : ParentId) (⟨1710,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary27)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1710

namespace Seed1711

private theorem seed_lookup : canonicalSeed (⟨1711,by decide⟩ : ParentId)=(⟨1711,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1711,by decide⟩ : ProductId)=(⟨1711,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1711,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1711,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1711,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1711,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1711,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1711,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1711,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1711,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history3 boundary_142

private theorem history4 : parentHistory (⟨1711,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨28,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1711,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary28 :=
  observation_of_lookups _ _ _ _ history4 boundary_28

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1711 : RawSeedAt 1711 := by
  change RawSeedCertificate (⟨1711,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1711,by decide⟩ : ParentId) (⟨1711,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1711

theorem certified : SeedBlock 106 := by
  change ∀ i : Fin 16, RawSeedAt (1696+i.val)
  exact Fin.cases (Seed1696.seed_at_1696)
    (Fin.cases (Seed1697.seed_at_1697)
    (Fin.cases (Seed1698.seed_at_1698)
    (Fin.cases (Seed1699.seed_at_1699)
    (Fin.cases (Seed1700.seed_at_1700)
    (Fin.cases (Seed1701.seed_at_1701)
    (Fin.cases (Seed1702.seed_at_1702)
    (Fin.cases (Seed1703.seed_at_1703)
    (Fin.cases (Seed1704.seed_at_1704)
    (Fin.cases (Seed1705.seed_at_1705)
    (Fin.cases (Seed1706.seed_at_1706)
    (Fin.cases (Seed1707.seed_at_1707)
    (Fin.cases (Seed1708.seed_at_1708)
    (Fin.cases (Seed1709.seed_at_1709)
    (Fin.cases (Seed1710.seed_at_1710)
    (Fin.cases (Seed1711.seed_at_1711)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block106.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block106

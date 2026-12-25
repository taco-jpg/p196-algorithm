import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block086

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed1376

private theorem seed_lookup : canonicalSeed (⟨1376,by decide⟩ : ParentId)=(⟨1376,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1376,by decide⟩ : ProductId)=(⟨1376,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary71 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_71 : row (⟨71,by decide⟩ : BaseId)=boundary71 := rfl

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

private theorem history0 : parentHistory (⟨1376,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1376,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history0 boundary_71

private theorem history1 : parentHistory (⟨1376,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1376,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1376,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1376,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1376,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1376,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history3 boundary_142

private theorem history4 : parentHistory (⟨1376,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨28,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1376,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary28 :=
  observation_of_lookups _ _ _ _ history4 boundary_28

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1376 : RawSeedAt 1376 := by
  change RawSeedCertificate (⟨1376,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1376,by decide⟩ : ParentId) (⟨1376,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142) (boundaryObservation boundary28)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1376

namespace Seed1377

private theorem seed_lookup : canonicalSeed (⟨1377,by decide⟩ : ParentId)=(⟨1377,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1377,by decide⟩ : ProductId)=(⟨1377,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary71 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_71 : row (⟨71,by decide⟩ : BaseId)=boundary71 := rfl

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

private theorem history0 : parentHistory (⟨1377,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1377,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history0 boundary_71

private theorem history1 : parentHistory (⟨1377,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1377,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1377,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1377,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1377,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨145,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1377,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary145 :=
  observation_of_lookups _ _ _ _ history3 boundary_145

private theorem history4 : parentHistory (⟨1377,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨33,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1377,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary33 :=
  observation_of_lookups _ _ _ _ history4 boundary_33

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary33)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1377 : RawSeedAt 1377 := by
  change RawSeedCertificate (⟨1377,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1377,by decide⟩ : ParentId) (⟨1377,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary33)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1377

namespace Seed1378

private theorem seed_lookup : canonicalSeed (⟨1378,by decide⟩ : ParentId)=(⟨1378,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1378,by decide⟩ : ProductId)=(⟨1378,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary71 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_71 : row (⟨71,by decide⟩ : BaseId)=boundary71 := rfl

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

private theorem history0 : parentHistory (⟨1378,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1378,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history0 boundary_71

private theorem history1 : parentHistory (⟨1378,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1378,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1378,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1378,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1378,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨145,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1378,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary145 :=
  observation_of_lookups _ _ _ _ history3 boundary_145

private theorem history4 : parentHistory (⟨1378,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨34,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1378,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary34 :=
  observation_of_lookups _ _ _ _ history4 boundary_34

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary34)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1378 : RawSeedAt 1378 := by
  change RawSeedCertificate (⟨1378,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1378,by decide⟩ : ParentId) (⟨1378,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary34)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1378

namespace Seed1379

private theorem seed_lookup : canonicalSeed (⟨1379,by decide⟩ : ParentId)=(⟨1379,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1379,by decide⟩ : ProductId)=(⟨1379,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary71 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_71 : row (⟨71,by decide⟩ : BaseId)=boundary71 := rfl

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

private theorem history0 : parentHistory (⟨1379,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1379,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history0 boundary_71

private theorem history1 : parentHistory (⟨1379,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1379,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1379,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1379,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1379,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨149,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1379,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary149 :=
  observation_of_lookups _ _ _ _ history3 boundary_149

private theorem history4 : parentHistory (⟨1379,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1379,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history4 boundary_20

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary149) (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1379 : RawSeedAt 1379 := by
  change RawSeedCertificate (⟨1379,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1379,by decide⟩ : ParentId) (⟨1379,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary149) (boundaryObservation boundary20)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1379

namespace Seed1380

private theorem seed_lookup : canonicalSeed (⟨1380,by decide⟩ : ParentId)=(⟨1380,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1380,by decide⟩ : ProductId)=(⟨1380,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary139 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_139 : row (⟨139,by decide⟩ : BaseId)=boundary139 := rfl

private def boundary25 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_25 : row (⟨25,by decide⟩ : BaseId)=boundary25 := rfl

private theorem history0 : parentHistory (⟨1380,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1380,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history0 boundary_72

private theorem history1 : parentHistory (⟨1380,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1380,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1380,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1380,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1380,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1380,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1380,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨25,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1380,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary25 :=
  observation_of_lookups _ _ _ _ history4 boundary_25

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1380 : RawSeedAt 1380 := by
  change RawSeedCertificate (⟨1380,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1380,by decide⟩ : ParentId) (⟨1380,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1380

namespace Seed1381

private theorem seed_lookup : canonicalSeed (⟨1381,by decide⟩ : ParentId)=(⟨1381,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1381,by decide⟩ : ProductId)=(⟨1381,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary139 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_139 : row (⟨139,by decide⟩ : BaseId)=boundary139 := rfl

private def boundary26 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_26 : row (⟨26,by decide⟩ : BaseId)=boundary26 := rfl

private theorem history0 : parentHistory (⟨1381,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1381,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history0 boundary_72

private theorem history1 : parentHistory (⟨1381,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1381,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1381,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1381,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1381,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1381,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1381,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨26,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1381,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary26 :=
  observation_of_lookups _ _ _ _ history4 boundary_26

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1381 : RawSeedAt 1381 := by
  change RawSeedCertificate (⟨1381,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1381,by decide⟩ : ParentId) (⟨1381,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1381

namespace Seed1382

private theorem seed_lookup : canonicalSeed (⟨1382,by decide⟩ : ParentId)=(⟨1382,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1382,by decide⟩ : ProductId)=(⟨1382,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private def boundary141 : Boundary :=
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_141 : row (⟨141,by decide⟩ : BaseId)=boundary141 := rfl

private def boundary29 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_29 : row (⟨29,by decide⟩ : BaseId)=boundary29 := rfl

private theorem history0 : parentHistory (⟨1382,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1382,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history0 boundary_72

private theorem history1 : parentHistory (⟨1382,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1382,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1382,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1382,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1382,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1382,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1382,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨29,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1382,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary29 :=
  observation_of_lookups _ _ _ _ history4 boundary_29

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary29)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1382 : RawSeedAt 1382 := by
  change RawSeedCertificate (⟨1382,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1382,by decide⟩ : ParentId) (⟨1382,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary29)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1382

namespace Seed1383

private theorem seed_lookup : canonicalSeed (⟨1383,by decide⟩ : ParentId)=(⟨1383,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1383,by decide⟩ : ProductId)=(⟨1383,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private def boundary141 : Boundary :=
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_141 : row (⟨141,by decide⟩ : BaseId)=boundary141 := rfl

private def boundary30 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_30 : row (⟨30,by decide⟩ : BaseId)=boundary30 := rfl

private theorem history0 : parentHistory (⟨1383,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1383,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history0 boundary_72

private theorem history1 : parentHistory (⟨1383,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1383,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1383,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1383,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1383,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1383,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1383,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨30,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1383,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary30 :=
  observation_of_lookups _ _ _ _ history4 boundary_30

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary30)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1383 : RawSeedAt 1383 := by
  change RawSeedCertificate (⟨1383,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1383,by decide⟩ : ParentId) (⟨1383,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary30)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1383

namespace Seed1384

private theorem seed_lookup : canonicalSeed (⟨1384,by decide⟩ : ParentId)=(⟨1384,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1384,by decide⟩ : ProductId)=(⟨1384,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private def boundary143 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_143 : row (⟨143,by decide⟩ : BaseId)=boundary143 := rfl

private def boundary35 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_35 : row (⟨35,by decide⟩ : BaseId)=boundary35 := rfl

private theorem history0 : parentHistory (⟨1384,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1384,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history0 boundary_72

private theorem history1 : parentHistory (⟨1384,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1384,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1384,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1384,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1384,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1384,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1384,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨35,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1384,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary35 :=
  observation_of_lookups _ _ _ _ history4 boundary_35

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary35)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1384 : RawSeedAt 1384 := by
  change RawSeedCertificate (⟨1384,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1384,by decide⟩ : ParentId) (⟨1384,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary35)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1384

namespace Seed1385

private theorem seed_lookup : canonicalSeed (⟨1385,by decide⟩ : ParentId)=(⟨1385,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1385,by decide⟩ : ProductId)=(⟨1385,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private def boundary143 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_143 : row (⟨143,by decide⟩ : BaseId)=boundary143 := rfl

private def boundary36 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_36 : row (⟨36,by decide⟩ : BaseId)=boundary36 := rfl

private theorem history0 : parentHistory (⟨1385,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1385,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history0 boundary_72

private theorem history1 : parentHistory (⟨1385,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1385,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1385,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1385,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1385,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1385,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1385,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨36,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1385,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary36 :=
  observation_of_lookups _ _ _ _ history4 boundary_36

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary36)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1385 : RawSeedAt 1385 := by
  change RawSeedCertificate (⟨1385,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1385,by decide⟩ : ParentId) (⟨1385,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary72) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary36)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1385

namespace Seed1386

private theorem seed_lookup : canonicalSeed (⟨1386,by decide⟩ : ParentId)=(⟨1386,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1386,by decide⟩ : ProductId)=(⟨1386,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary144 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_144 : row (⟨144,by decide⟩ : BaseId)=boundary144 := rfl

private def boundary37 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_37 : row (⟨37,by decide⟩ : BaseId)=boundary37 := rfl

private theorem history0 : parentHistory (⟨1386,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1386,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history0 boundary_72

private theorem history1 : parentHistory (⟨1386,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1386,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1386,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1386,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history2 boundary_133

private theorem history3 : parentHistory (⟨1386,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1386,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history3 boundary_144

private theorem history4 : parentHistory (⟨1386,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨37,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1386,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary37 :=
  observation_of_lookups _ _ _ _ history4 boundary_37

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1386 : RawSeedAt 1386 := by
  change RawSeedCertificate (⟨1386,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1386,by decide⟩ : ParentId) (⟨1386,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1386

namespace Seed1387

private theorem seed_lookup : canonicalSeed (⟨1387,by decide⟩ : ParentId)=(⟨1387,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1387,by decide⟩ : ProductId)=(⟨1387,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary144 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_144 : row (⟨144,by decide⟩ : BaseId)=boundary144 := rfl

private def boundary38 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_38 : row (⟨38,by decide⟩ : BaseId)=boundary38 := rfl

private theorem history0 : parentHistory (⟨1387,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1387,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history0 boundary_72

private theorem history1 : parentHistory (⟨1387,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1387,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1387,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1387,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history2 boundary_133

private theorem history3 : parentHistory (⟨1387,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1387,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history3 boundary_144

private theorem history4 : parentHistory (⟨1387,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨38,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1387,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary38 :=
  observation_of_lookups _ _ _ _ history4 boundary_38

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1387 : RawSeedAt 1387 := by
  change RawSeedCertificate (⟨1387,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1387,by decide⟩ : ParentId) (⟨1387,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1387

namespace Seed1388

private theorem seed_lookup : canonicalSeed (⟨1388,by decide⟩ : ParentId)=(⟨1388,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1388,by decide⟩ : ProductId)=(⟨1388,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private def boundary146 : Boundary :=
  ⟨⟨5,by decide⟩,⟨8,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_146 : row (⟨146,by decide⟩ : BaseId)=boundary146 := rfl

private def boundary39 : Boundary :=
  ⟨⟨0,by decide⟩,⟨17,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_39 : row (⟨39,by decide⟩ : BaseId)=boundary39 := rfl

private theorem history0 : parentHistory (⟨1388,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1388,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history0 boundary_72

private theorem history1 : parentHistory (⟨1388,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1388,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1388,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1388,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history2 boundary_134

private theorem history3 : parentHistory (⟨1388,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1388,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history3 boundary_146

private theorem history4 : parentHistory (⟨1388,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨39,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1388,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary39 :=
  observation_of_lookups _ _ _ _ history4 boundary_39

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary39)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1388 : RawSeedAt 1388 := by
  change RawSeedCertificate (⟨1388,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1388,by decide⟩ : ParentId) (⟨1388,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary39)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1388

namespace Seed1389

private theorem seed_lookup : canonicalSeed (⟨1389,by decide⟩ : ParentId)=(⟨1389,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1389,by decide⟩ : ProductId)=(⟨1389,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary72 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_72 : row (⟨72,by decide⟩ : BaseId)=boundary72 := rfl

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

private theorem history0 : parentHistory (⟨1389,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨72,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1389,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary72 :=
  observation_of_lookups _ _ _ _ history0 boundary_72

private theorem history1 : parentHistory (⟨1389,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1389,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1389,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1389,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history2 boundary_134

private theorem history3 : parentHistory (⟨1389,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1389,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history3 boundary_146

private theorem history4 : parentHistory (⟨1389,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨40,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1389,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary40 :=
  observation_of_lookups _ _ _ _ history4 boundary_40

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary40)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1389 : RawSeedAt 1389 := by
  change RawSeedCertificate (⟨1389,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1389,by decide⟩ : ParentId) (⟨1389,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary72) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary40)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1389

namespace Seed1390

private theorem seed_lookup : canonicalSeed (⟨1390,by decide⟩ : ParentId)=(⟨1390,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1390,by decide⟩ : ProductId)=(⟨1390,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary73 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_73 : row (⟨73,by decide⟩ : BaseId)=boundary73 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary139 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_139 : row (⟨139,by decide⟩ : BaseId)=boundary139 := rfl

private def boundary25 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_25 : row (⟨25,by decide⟩ : BaseId)=boundary25 := rfl

private theorem history0 : parentHistory (⟨1390,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨73,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1390,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary73 :=
  observation_of_lookups _ _ _ _ history0 boundary_73

private theorem history1 : parentHistory (⟨1390,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1390,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1390,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1390,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1390,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1390,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1390,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨25,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1390,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary25 :=
  observation_of_lookups _ _ _ _ history4 boundary_25

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary73) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1390 : RawSeedAt 1390 := by
  change RawSeedCertificate (⟨1390,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1390,by decide⟩ : ParentId) (⟨1390,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary73) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1390

namespace Seed1391

private theorem seed_lookup : canonicalSeed (⟨1391,by decide⟩ : ParentId)=(⟨1391,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1391,by decide⟩ : ProductId)=(⟨1391,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary73 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_73 : row (⟨73,by decide⟩ : BaseId)=boundary73 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary139 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_139 : row (⟨139,by decide⟩ : BaseId)=boundary139 := rfl

private def boundary26 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_26 : row (⟨26,by decide⟩ : BaseId)=boundary26 := rfl

private theorem history0 : parentHistory (⟨1391,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨73,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1391,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary73 :=
  observation_of_lookups _ _ _ _ history0 boundary_73

private theorem history1 : parentHistory (⟨1391,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1391,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1391,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1391,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1391,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1391,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1391,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨26,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1391,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary26 :=
  observation_of_lookups _ _ _ _ history4 boundary_26

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary73) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1391 : RawSeedAt 1391 := by
  change RawSeedCertificate (⟨1391,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1391,by decide⟩ : ParentId) (⟨1391,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary73) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1391

theorem certified : SeedBlock 86 := by
  change ∀ i : Fin 16, RawSeedAt (1376+i.val)
  exact Fin.cases (Seed1376.seed_at_1376)
    (Fin.cases (Seed1377.seed_at_1377)
    (Fin.cases (Seed1378.seed_at_1378)
    (Fin.cases (Seed1379.seed_at_1379)
    (Fin.cases (Seed1380.seed_at_1380)
    (Fin.cases (Seed1381.seed_at_1381)
    (Fin.cases (Seed1382.seed_at_1382)
    (Fin.cases (Seed1383.seed_at_1383)
    (Fin.cases (Seed1384.seed_at_1384)
    (Fin.cases (Seed1385.seed_at_1385)
    (Fin.cases (Seed1386.seed_at_1386)
    (Fin.cases (Seed1387.seed_at_1387)
    (Fin.cases (Seed1388.seed_at_1388)
    (Fin.cases (Seed1389.seed_at_1389)
    (Fin.cases (Seed1390.seed_at_1390)
    (Fin.cases (Seed1391.seed_at_1391)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block086.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block086

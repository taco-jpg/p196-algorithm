import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block067

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed1072

private theorem seed_lookup : canonicalSeed (⟨1072,by decide⟩ : ParentId)=(⟨1072,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1072,by decide⟩ : ProductId)=(⟨1072,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary71 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_71 : row (⟨71,by decide⟩ : BaseId)=boundary71 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary135 : Boundary :=
  ⟨⟨5,by decide⟩,⟨0,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_135 : row (⟨135,by decide⟩ : BaseId)=boundary135 := rfl

private theorem history0 : parentHistory (⟨1072,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1072,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1072,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1072,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history1 boundary_71

private theorem history2 : parentHistory (⟨1072,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1072,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1072,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1072,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1072,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨135,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1072,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary135 :=
  observation_of_lookups _ _ _ _ history4 boundary_135

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary135)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1072 : RawSeedAt 1072 := by
  change RawSeedCertificate (⟨1072,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1072,by decide⟩ : ParentId) (⟨1072,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary135)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1072

namespace Seed1073

private theorem seed_lookup : canonicalSeed (⟨1073,by decide⟩ : ParentId)=(⟨1073,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1073,by decide⟩ : ProductId)=(⟨1073,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary71 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_71 : row (⟨71,by decide⟩ : BaseId)=boundary71 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary136 : Boundary :=
  ⟨⟨5,by decide⟩,⟨1,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_136 : row (⟨136,by decide⟩ : BaseId)=boundary136 := rfl

private theorem history0 : parentHistory (⟨1073,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1073,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1073,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1073,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history1 boundary_71

private theorem history2 : parentHistory (⟨1073,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1073,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1073,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1073,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1073,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨136,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1073,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary136 :=
  observation_of_lookups _ _ _ _ history4 boundary_136

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1073 : RawSeedAt 1073 := by
  change RawSeedCertificate (⟨1073,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1073,by decide⟩ : ParentId) (⟨1073,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1073

namespace Seed1074

private theorem seed_lookup : canonicalSeed (⟨1074,by decide⟩ : ParentId)=(⟨1074,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1074,by decide⟩ : ProductId)=(⟨1074,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary71 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_71 : row (⟨71,by decide⟩ : BaseId)=boundary71 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary137 : Boundary :=
  ⟨⟨5,by decide⟩,⟨2,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_137 : row (⟨137,by decide⟩ : BaseId)=boundary137 := rfl

private theorem history0 : parentHistory (⟨1074,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1074,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1074,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1074,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history1 boundary_71

private theorem history2 : parentHistory (⟨1074,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1074,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1074,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1074,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1074,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨137,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1074,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary137 :=
  observation_of_lookups _ _ _ _ history4 boundary_137

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1074 : RawSeedAt 1074 := by
  change RawSeedCertificate (⟨1074,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1074,by decide⟩ : ParentId) (⟨1074,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1074

namespace Seed1075

private theorem seed_lookup : canonicalSeed (⟨1075,by decide⟩ : ParentId)=(⟨1075,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1075,by decide⟩ : ProductId)=(⟨1075,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary71 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_71 : row (⟨71,by decide⟩ : BaseId)=boundary71 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary138 : Boundary :=
  ⟨⟨5,by decide⟩,⟨4,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_138 : row (⟨138,by decide⟩ : BaseId)=boundary138 := rfl

private theorem history0 : parentHistory (⟨1075,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1075,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1075,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1075,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history1 boundary_71

private theorem history2 : parentHistory (⟨1075,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1075,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1075,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1075,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1075,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨138,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1075,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary138 :=
  observation_of_lookups _ _ _ _ history4 boundary_138

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1075 : RawSeedAt 1075 := by
  change RawSeedCertificate (⟨1075,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1075,by decide⟩ : ParentId) (⟨1075,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1075

namespace Seed1076

private theorem seed_lookup : canonicalSeed (⟨1076,by decide⟩ : ParentId)=(⟨1076,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1076,by decide⟩ : ProductId)=(⟨1076,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary71 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_71 : row (⟨71,by decide⟩ : BaseId)=boundary71 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary140 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_140 : row (⟨140,by decide⟩ : BaseId)=boundary140 := rfl

private theorem history0 : parentHistory (⟨1076,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1076,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1076,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1076,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history1 boundary_71

private theorem history2 : parentHistory (⟨1076,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1076,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1076,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1076,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1076,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨140,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1076,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary140 :=
  observation_of_lookups _ _ _ _ history4 boundary_140

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1076 : RawSeedAt 1076 := by
  change RawSeedCertificate (⟨1076,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1076,by decide⟩ : ParentId) (⟨1076,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1076

namespace Seed1077

private theorem seed_lookup : canonicalSeed (⟨1077,by decide⟩ : ParentId)=(⟨1077,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1077,by decide⟩ : ProductId)=(⟨1077,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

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

private theorem history0 : parentHistory (⟨1077,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1077,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1077,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1077,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history1 boundary_71

private theorem history2 : parentHistory (⟨1077,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1077,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1077,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1077,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1077,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1077,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history4 boundary_142

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1077 : RawSeedAt 1077 := by
  change RawSeedCertificate (⟨1077,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1077,by decide⟩ : ParentId) (⟨1077,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1077

namespace Seed1078

private theorem seed_lookup : canonicalSeed (⟨1078,by decide⟩ : ParentId)=(⟨1078,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1078,by decide⟩ : ProductId)=(⟨1078,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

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

private theorem history0 : parentHistory (⟨1078,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1078,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1078,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1078,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history1 boundary_71

private theorem history2 : parentHistory (⟨1078,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1078,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1078,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1078,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1078,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨145,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1078,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary145 :=
  observation_of_lookups _ _ _ _ history4 boundary_145

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1078 : RawSeedAt 1078 := by
  change RawSeedCertificate (⟨1078,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1078,by decide⟩ : ParentId) (⟨1078,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1078

namespace Seed1079

private theorem seed_lookup : canonicalSeed (⟨1079,by decide⟩ : ParentId)=(⟨1079,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1079,by decide⟩ : ProductId)=(⟨1079,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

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

private theorem history0 : parentHistory (⟨1079,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1079,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1079,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1079,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history1 boundary_71

private theorem history2 : parentHistory (⟨1079,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1079,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1079,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1079,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1079,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨149,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1079,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary149 :=
  observation_of_lookups _ _ _ _ history4 boundary_149

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary149)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1079 : RawSeedAt 1079 := by
  change RawSeedCertificate (⟨1079,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1079,by decide⟩ : ParentId) (⟨1079,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary149)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1079

namespace Seed1080

private theorem seed_lookup : canonicalSeed (⟨1080,by decide⟩ : ParentId)=(⟨1080,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1080,by decide⟩ : ProductId)=(⟨1080,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary57 : Boundary :=
  ⟨⟨1,by decide⟩,⟨14,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_57 : row (⟨57,by decide⟩ : BaseId)=boundary57 := rfl

private def boundary80 : Boundary :=
  ⟨⟨2,by decide⟩,⟨9,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_80 : row (⟨80,by decide⟩ : BaseId)=boundary80 := rfl

private def boundary96 : Boundary :=
  ⟨⟨3,by decide⟩,⟨5,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_96 : row (⟨96,by decide⟩ : BaseId)=boundary96 := rfl

private def boundary120 : Boundary :=
  ⟨⟨4,by decide⟩,⟨10,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_120 : row (⟨120,by decide⟩ : BaseId)=boundary120 := rfl

private def boundary150 : Boundary :=
  ⟨⟨5,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩,⟨15,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_150 : row (⟨150,by decide⟩ : BaseId)=boundary150 := rfl

private theorem history0 : parentHistory (⟨1080,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨57,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1080,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary57 :=
  observation_of_lookups _ _ _ _ history0 boundary_57

private theorem history1 : parentHistory (⟨1080,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1080,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history1 boundary_80

private theorem history2 : parentHistory (⟨1080,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨96,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1080,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary96 :=
  observation_of_lookups _ _ _ _ history2 boundary_96

private theorem history3 : parentHistory (⟨1080,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨120,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1080,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary120 :=
  observation_of_lookups _ _ _ _ history3 boundary_120

private theorem history4 : parentHistory (⟨1080,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨150,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1080,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary150 :=
  observation_of_lookups _ _ _ _ history4 boundary_150

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary96) (boundaryObservation boundary120) (boundaryObservation boundary150)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1080 : RawSeedAt 1080 := by
  change RawSeedCertificate (⟨1080,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1080,by decide⟩ : ParentId) (⟨1080,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary96) (boundaryObservation boundary120) (boundaryObservation boundary150)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1080

namespace Seed1081

private theorem seed_lookup : canonicalSeed (⟨1081,by decide⟩ : ParentId)=(⟨1081,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1081,by decide⟩ : ProductId)=(⟨1081,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary57 : Boundary :=
  ⟨⟨1,by decide⟩,⟨14,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_57 : row (⟨57,by decide⟩ : BaseId)=boundary57 := rfl

private def boundary80 : Boundary :=
  ⟨⟨2,by decide⟩,⟨9,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_80 : row (⟨80,by decide⟩ : BaseId)=boundary80 := rfl

private def boundary98 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_98 : row (⟨98,by decide⟩ : BaseId)=boundary98 := rfl

private def boundary122 : Boundary :=
  ⟨⟨4,by decide⟩,⟨12,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_122 : row (⟨122,by decide⟩ : BaseId)=boundary122 := rfl

private def boundary147 : Boundary :=
  ⟨⟨5,by decide⟩,⟨9,by decide⟩,⟨2,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_147 : row (⟨147,by decide⟩ : BaseId)=boundary147 := rfl

private theorem history0 : parentHistory (⟨1081,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨57,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1081,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary57 :=
  observation_of_lookups _ _ _ _ history0 boundary_57

private theorem history1 : parentHistory (⟨1081,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1081,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history1 boundary_80

private theorem history2 : parentHistory (⟨1081,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨98,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1081,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary98 :=
  observation_of_lookups _ _ _ _ history2 boundary_98

private theorem history3 : parentHistory (⟨1081,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1081,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
  observation_of_lookups _ _ _ _ history3 boundary_122

private theorem history4 : parentHistory (⟨1081,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨147,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1081,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary147 :=
  observation_of_lookups _ _ _ _ history4 boundary_147

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary98) (boundaryObservation boundary122) (boundaryObservation boundary147)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1081 : RawSeedAt 1081 := by
  change RawSeedCertificate (⟨1081,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1081,by decide⟩ : ParentId) (⟨1081,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary98) (boundaryObservation boundary122) (boundaryObservation boundary147)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1081

namespace Seed1082

private theorem seed_lookup : canonicalSeed (⟨1082,by decide⟩ : ParentId)=(⟨1082,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1082,by decide⟩ : ProductId)=(⟨1082,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary57 : Boundary :=
  ⟨⟨1,by decide⟩,⟨14,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_57 : row (⟨57,by decide⟩ : BaseId)=boundary57 := rfl

private def boundary80 : Boundary :=
  ⟨⟨2,by decide⟩,⟨9,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_80 : row (⟨80,by decide⟩ : BaseId)=boundary80 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary139 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_139 : row (⟨139,by decide⟩ : BaseId)=boundary139 := rfl

private theorem history0 : parentHistory (⟨1082,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨57,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1082,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary57 :=
  observation_of_lookups _ _ _ _ history0 boundary_57

private theorem history1 : parentHistory (⟨1082,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1082,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history1 boundary_80

private theorem history2 : parentHistory (⟨1082,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1082,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history2 boundary_100

private theorem history3 : parentHistory (⟨1082,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1082,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history3 boundary_127

private theorem history4 : parentHistory (⟨1082,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1082,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history4 boundary_139

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary139)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1082 : RawSeedAt 1082 := by
  change RawSeedCertificate (⟨1082,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1082,by decide⟩ : ParentId) (⟨1082,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary139)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1082

namespace Seed1083

private theorem seed_lookup : canonicalSeed (⟨1083,by decide⟩ : ParentId)=(⟨1083,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1083,by decide⟩ : ProductId)=(⟨1083,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary57 : Boundary :=
  ⟨⟨1,by decide⟩,⟨14,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_57 : row (⟨57,by decide⟩ : BaseId)=boundary57 := rfl

private def boundary80 : Boundary :=
  ⟨⟨2,by decide⟩,⟨9,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_80 : row (⟨80,by decide⟩ : BaseId)=boundary80 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary141 : Boundary :=
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_141 : row (⟨141,by decide⟩ : BaseId)=boundary141 := rfl

private theorem history0 : parentHistory (⟨1083,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨57,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1083,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary57 :=
  observation_of_lookups _ _ _ _ history0 boundary_57

private theorem history1 : parentHistory (⟨1083,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1083,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history1 boundary_80

private theorem history2 : parentHistory (⟨1083,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1083,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history2 boundary_100

private theorem history3 : parentHistory (⟨1083,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1083,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history3 boundary_127

private theorem history4 : parentHistory (⟨1083,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1083,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history4 boundary_141

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary141)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1083 : RawSeedAt 1083 := by
  change RawSeedCertificate (⟨1083,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1083,by decide⟩ : ParentId) (⟨1083,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary141)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1083

namespace Seed1084

private theorem seed_lookup : canonicalSeed (⟨1084,by decide⟩ : ParentId)=(⟨1084,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1084,by decide⟩ : ProductId)=(⟨1084,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary57 : Boundary :=
  ⟨⟨1,by decide⟩,⟨14,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_57 : row (⟨57,by decide⟩ : BaseId)=boundary57 := rfl

private def boundary80 : Boundary :=
  ⟨⟨2,by decide⟩,⟨9,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_80 : row (⟨80,by decide⟩ : BaseId)=boundary80 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary127 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_127 : row (⟨127,by decide⟩ : BaseId)=boundary127 := rfl

private def boundary143 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_143 : row (⟨143,by decide⟩ : BaseId)=boundary143 := rfl

private theorem history0 : parentHistory (⟨1084,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨57,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1084,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary57 :=
  observation_of_lookups _ _ _ _ history0 boundary_57

private theorem history1 : parentHistory (⟨1084,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1084,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history1 boundary_80

private theorem history2 : parentHistory (⟨1084,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1084,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history2 boundary_100

private theorem history3 : parentHistory (⟨1084,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1084,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history3 boundary_127

private theorem history4 : parentHistory (⟨1084,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1084,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history4 boundary_143

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary143)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1084 : RawSeedAt 1084 := by
  change RawSeedCertificate (⟨1084,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1084,by decide⟩ : ParentId) (⟨1084,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary143)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1084

namespace Seed1085

private theorem seed_lookup : canonicalSeed (⟨1085,by decide⟩ : ParentId)=(⟨1085,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1085,by decide⟩ : ProductId)=(⟨1085,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary57 : Boundary :=
  ⟨⟨1,by decide⟩,⟨14,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_57 : row (⟨57,by decide⟩ : BaseId)=boundary57 := rfl

private def boundary80 : Boundary :=
  ⟨⟨2,by decide⟩,⟨9,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_80 : row (⟨80,by decide⟩ : BaseId)=boundary80 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private def boundary141 : Boundary :=
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_141 : row (⟨141,by decide⟩ : BaseId)=boundary141 := rfl

private theorem history0 : parentHistory (⟨1085,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨57,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1085,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary57 :=
  observation_of_lookups _ _ _ _ history0 boundary_57

private theorem history1 : parentHistory (⟨1085,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1085,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history1 boundary_80

private theorem history2 : parentHistory (⟨1085,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1085,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history2 boundary_100

private theorem history3 : parentHistory (⟨1085,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1085,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history3 boundary_128

private theorem history4 : parentHistory (⟨1085,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1085,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history4 boundary_141

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary141)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1085 : RawSeedAt 1085 := by
  change RawSeedCertificate (⟨1085,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1085,by decide⟩ : ParentId) (⟨1085,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary141)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1085

namespace Seed1086

private theorem seed_lookup : canonicalSeed (⟨1086,by decide⟩ : ParentId)=(⟨1086,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1086,by decide⟩ : ProductId)=(⟨1086,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary57 : Boundary :=
  ⟨⟨1,by decide⟩,⟨14,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_57 : row (⟨57,by decide⟩ : BaseId)=boundary57 := rfl

private def boundary80 : Boundary :=
  ⟨⟨2,by decide⟩,⟨9,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_80 : row (⟨80,by decide⟩ : BaseId)=boundary80 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private def boundary143 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_143 : row (⟨143,by decide⟩ : BaseId)=boundary143 := rfl

private theorem history0 : parentHistory (⟨1086,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨57,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1086,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary57 :=
  observation_of_lookups _ _ _ _ history0 boundary_57

private theorem history1 : parentHistory (⟨1086,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1086,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history1 boundary_80

private theorem history2 : parentHistory (⟨1086,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1086,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history2 boundary_100

private theorem history3 : parentHistory (⟨1086,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1086,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history3 boundary_128

private theorem history4 : parentHistory (⟨1086,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1086,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history4 boundary_143

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary143)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1086 : RawSeedAt 1086 := by
  change RawSeedCertificate (⟨1086,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1086,by decide⟩ : ParentId) (⟨1086,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary143)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1086

namespace Seed1087

private theorem seed_lookup : canonicalSeed (⟨1087,by decide⟩ : ParentId)=(⟨1087,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1087,by decide⟩ : ProductId)=(⟨1087,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary57 : Boundary :=
  ⟨⟨1,by decide⟩,⟨14,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_57 : row (⟨57,by decide⟩ : BaseId)=boundary57 := rfl

private def boundary80 : Boundary :=
  ⟨⟨2,by decide⟩,⟨9,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_80 : row (⟨80,by decide⟩ : BaseId)=boundary80 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary144 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_144 : row (⟨144,by decide⟩ : BaseId)=boundary144 := rfl

private theorem history0 : parentHistory (⟨1087,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨57,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1087,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary57 :=
  observation_of_lookups _ _ _ _ history0 boundary_57

private theorem history1 : parentHistory (⟨1087,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1087,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history1 boundary_80

private theorem history2 : parentHistory (⟨1087,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1087,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history2 boundary_103

private theorem history3 : parentHistory (⟨1087,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1087,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history3 boundary_133

private theorem history4 : parentHistory (⟨1087,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1087,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history4 boundary_144

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary144)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1087 : RawSeedAt 1087 := by
  change RawSeedCertificate (⟨1087,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1087,by decide⟩ : ParentId) (⟨1087,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary57) (boundaryObservation boundary80) (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary144)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1087

theorem certified : SeedBlock 67 := by
  change ∀ i : Fin 16, RawSeedAt (1072+i.val)
  exact Fin.cases (Seed1072.seed_at_1072)
    (Fin.cases (Seed1073.seed_at_1073)
    (Fin.cases (Seed1074.seed_at_1074)
    (Fin.cases (Seed1075.seed_at_1075)
    (Fin.cases (Seed1076.seed_at_1076)
    (Fin.cases (Seed1077.seed_at_1077)
    (Fin.cases (Seed1078.seed_at_1078)
    (Fin.cases (Seed1079.seed_at_1079)
    (Fin.cases (Seed1080.seed_at_1080)
    (Fin.cases (Seed1081.seed_at_1081)
    (Fin.cases (Seed1082.seed_at_1082)
    (Fin.cases (Seed1083.seed_at_1083)
    (Fin.cases (Seed1084.seed_at_1084)
    (Fin.cases (Seed1085.seed_at_1085)
    (Fin.cases (Seed1086.seed_at_1086)
    (Fin.cases (Seed1087.seed_at_1087)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block067.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block067

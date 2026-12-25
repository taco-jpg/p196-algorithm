import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block098

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed1568

private theorem seed_lookup : canonicalSeed (⟨1568,by decide⟩ : ParentId)=(⟨1568,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1568,by decide⟩ : ProductId)=(⟨1568,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary79 : Boundary :=
  ⟨⟨2,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_79 : row (⟨79,by decide⟩ : BaseId)=boundary79 := rfl

private def boundary110 : Boundary :=
  ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private def boundary131 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_131 : row (⟨131,by decide⟩ : BaseId)=boundary131 := rfl

private def boundary156 : Boundary :=
  ⟨⟨5,by decide⟩,⟨14,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_156 : row (⟨156,by decide⟩ : BaseId)=boundary156 := rfl

private def boundary18 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_18 : row (⟨18,by decide⟩ : BaseId)=boundary18 := rfl

private theorem history0 : parentHistory (⟨1568,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨79,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1568,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary79 :=
  observation_of_lookups _ _ _ _ history0 boundary_79

private theorem history1 : parentHistory (⟨1568,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨110,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1568,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary110 :=
  observation_of_lookups _ _ _ _ history1 boundary_110

private theorem history2 : parentHistory (⟨1568,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨131,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1568,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary131 :=
  observation_of_lookups _ _ _ _ history2 boundary_131

private theorem history3 : parentHistory (⟨1568,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨156,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1568,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary156 :=
  observation_of_lookups _ _ _ _ history3 boundary_156

private theorem history4 : parentHistory (⟨1568,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨18,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1568,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary18 :=
  observation_of_lookups _ _ _ _ history4 boundary_18

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary79) (boundaryObservation boundary110) (boundaryObservation boundary131) (boundaryObservation boundary156) (boundaryObservation boundary18)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1568 : RawSeedAt 1568 := by
  change RawSeedCertificate (⟨1568,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1568,by decide⟩ : ParentId) (⟨1568,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary79) (boundaryObservation boundary110) (boundaryObservation boundary131) (boundaryObservation boundary156) (boundaryObservation boundary18)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1568

namespace Seed1569

private theorem seed_lookup : canonicalSeed (⟨1569,by decide⟩ : ParentId)=(⟨1569,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1569,by decide⟩ : ProductId)=(⟨1569,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary79 : Boundary :=
  ⟨⟨2,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_79 : row (⟨79,by decide⟩ : BaseId)=boundary79 := rfl

private def boundary110 : Boundary :=
  ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private def boundary154 : Boundary :=
  ⟨⟨5,by decide⟩,⟨12,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_154 : row (⟨154,by decide⟩ : BaseId)=boundary154 := rfl

private def boundary14 : Boundary :=
  ⟨⟨0,by decide⟩,⟨6,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_14 : row (⟨14,by decide⟩ : BaseId)=boundary14 := rfl

private theorem history0 : parentHistory (⟨1569,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨79,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1569,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary79 :=
  observation_of_lookups _ _ _ _ history0 boundary_79

private theorem history1 : parentHistory (⟨1569,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨110,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1569,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary110 :=
  observation_of_lookups _ _ _ _ history1 boundary_110

private theorem history2 : parentHistory (⟨1569,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨132,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1569,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary132 :=
  observation_of_lookups _ _ _ _ history2 boundary_132

private theorem history3 : parentHistory (⟨1569,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨154,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1569,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary154 :=
  observation_of_lookups _ _ _ _ history3 boundary_154

private theorem history4 : parentHistory (⟨1569,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨14,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1569,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary14 :=
  observation_of_lookups _ _ _ _ history4 boundary_14

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary79) (boundaryObservation boundary110) (boundaryObservation boundary132) (boundaryObservation boundary154) (boundaryObservation boundary14)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1569 : RawSeedAt 1569 := by
  change RawSeedCertificate (⟨1569,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1569,by decide⟩ : ParentId) (⟨1569,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary79) (boundaryObservation boundary110) (boundaryObservation boundary132) (boundaryObservation boundary154) (boundaryObservation boundary14)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1569

namespace Seed1570

private theorem seed_lookup : canonicalSeed (⟨1570,by decide⟩ : ParentId)=(⟨1570,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1570,by decide⟩ : ProductId)=(⟨1570,by decide⟩,⟨1,by decide⟩) := rfl

private def boundary79 : Boundary :=
  ⟨⟨2,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_79 : row (⟨79,by decide⟩ : BaseId)=boundary79 := rfl

private def boundary110 : Boundary :=
  ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private def boundary155 : Boundary :=
  ⟨⟨5,by decide⟩,⟨13,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_155 : row (⟨155,by decide⟩ : BaseId)=boundary155 := rfl

private def boundary17 : Boundary :=
  ⟨⟨0,by decide⟩,⟨8,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_17 : row (⟨17,by decide⟩ : BaseId)=boundary17 := rfl

private theorem history0 : parentHistory (⟨1570,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨79,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1570,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary79 :=
  observation_of_lookups _ _ _ _ history0 boundary_79

private theorem history1 : parentHistory (⟨1570,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨110,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1570,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary110 :=
  observation_of_lookups _ _ _ _ history1 boundary_110

private theorem history2 : parentHistory (⟨1570,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨132,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1570,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary132 :=
  observation_of_lookups _ _ _ _ history2 boundary_132

private theorem history3 : parentHistory (⟨1570,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨155,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1570,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary155 :=
  observation_of_lookups _ _ _ _ history3 boundary_155

private theorem history4 : parentHistory (⟨1570,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨17,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1570,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary17 :=
  observation_of_lookups _ _ _ _ history4 boundary_17

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary79) (boundaryObservation boundary110) (boundaryObservation boundary132) (boundaryObservation boundary155) (boundaryObservation boundary17)=(⟨1,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1570 : RawSeedAt 1570 := by
  change RawSeedCertificate (⟨1570,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1570,by decide⟩ : ParentId) (⟨1570,by decide⟩ : ProductId) (⟨1,by decide⟩ : PackedState)
    (boundaryObservation boundary79) (boundaryObservation boundary110) (boundaryObservation boundary132) (boundaryObservation boundary155) (boundaryObservation boundary17)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1570

namespace Seed1571

private theorem seed_lookup : canonicalSeed (⟨1571,by decide⟩ : ParentId)=(⟨1571,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1571,by decide⟩ : ProductId)=(⟨1571,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary79 : Boundary :=
  ⟨⟨2,by decide⟩,⟨8,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_79 : row (⟨79,by decide⟩ : BaseId)=boundary79 := rfl

private def boundary110 : Boundary :=
  ⟨⟨3,by decide⟩,⟨17,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_110 : row (⟨110,by decide⟩ : BaseId)=boundary110 := rfl

private def boundary132 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_132 : row (⟨132,by decide⟩ : BaseId)=boundary132 := rfl

private def boundary156 : Boundary :=
  ⟨⟨5,by decide⟩,⟨14,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_156 : row (⟨156,by decide⟩ : BaseId)=boundary156 := rfl

private def boundary18 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_18 : row (⟨18,by decide⟩ : BaseId)=boundary18 := rfl

private theorem history0 : parentHistory (⟨1571,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨79,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1571,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary79 :=
  observation_of_lookups _ _ _ _ history0 boundary_79

private theorem history1 : parentHistory (⟨1571,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨110,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1571,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary110 :=
  observation_of_lookups _ _ _ _ history1 boundary_110

private theorem history2 : parentHistory (⟨1571,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨132,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1571,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary132 :=
  observation_of_lookups _ _ _ _ history2 boundary_132

private theorem history3 : parentHistory (⟨1571,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨156,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1571,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary156 :=
  observation_of_lookups _ _ _ _ history3 boundary_156

private theorem history4 : parentHistory (⟨1571,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨18,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1571,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary18 :=
  observation_of_lookups _ _ _ _ history4 boundary_18

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary79) (boundaryObservation boundary110) (boundaryObservation boundary132) (boundaryObservation boundary156) (boundaryObservation boundary18)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1571 : RawSeedAt 1571 := by
  change RawSeedCertificate (⟨1571,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1571,by decide⟩ : ParentId) (⟨1571,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary79) (boundaryObservation boundary110) (boundaryObservation boundary132) (boundaryObservation boundary156) (boundaryObservation boundary18)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1571

namespace Seed1572

private theorem seed_lookup : canonicalSeed (⟨1572,by decide⟩ : ParentId)=(⟨1572,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1572,by decide⟩ : ProductId)=(⟨1572,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary2 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_2 : row (⟨2,by decide⟩ : BaseId)=boundary2 := rfl

private theorem history0 : parentHistory (⟨1572,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1572,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history0 boundary_80

private theorem history1 : parentHistory (⟨1572,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨96,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1572,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary96 :=
  observation_of_lookups _ _ _ _ history1 boundary_96

private theorem history2 : parentHistory (⟨1572,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨120,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1572,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary120 :=
  observation_of_lookups _ _ _ _ history2 boundary_120

private theorem history3 : parentHistory (⟨1572,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨150,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1572,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary150 :=
  observation_of_lookups _ _ _ _ history3 boundary_150

private theorem history4 : parentHistory (⟨1572,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨2,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1572,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary2 :=
  observation_of_lookups _ _ _ _ history4 boundary_2

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary80) (boundaryObservation boundary96) (boundaryObservation boundary120) (boundaryObservation boundary150) (boundaryObservation boundary2)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1572 : RawSeedAt 1572 := by
  change RawSeedCertificate (⟨1572,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1572,by decide⟩ : ParentId) (⟨1572,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary80) (boundaryObservation boundary96) (boundaryObservation boundary120) (boundaryObservation boundary150) (boundaryObservation boundary2)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1572

namespace Seed1573

private theorem seed_lookup : canonicalSeed (⟨1573,by decide⟩ : ParentId)=(⟨1573,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1573,by decide⟩ : ProductId)=(⟨1573,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary3 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_3 : row (⟨3,by decide⟩ : BaseId)=boundary3 := rfl

private theorem history0 : parentHistory (⟨1573,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1573,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history0 boundary_80

private theorem history1 : parentHistory (⟨1573,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨96,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1573,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary96 :=
  observation_of_lookups _ _ _ _ history1 boundary_96

private theorem history2 : parentHistory (⟨1573,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨120,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1573,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary120 :=
  observation_of_lookups _ _ _ _ history2 boundary_120

private theorem history3 : parentHistory (⟨1573,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨150,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1573,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary150 :=
  observation_of_lookups _ _ _ _ history3 boundary_150

private theorem history4 : parentHistory (⟨1573,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨3,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1573,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary3 :=
  observation_of_lookups _ _ _ _ history4 boundary_3

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary80) (boundaryObservation boundary96) (boundaryObservation boundary120) (boundaryObservation boundary150) (boundaryObservation boundary3)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1573 : RawSeedAt 1573 := by
  change RawSeedCertificate (⟨1573,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1573,by decide⟩ : ParentId) (⟨1573,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary80) (boundaryObservation boundary96) (boundaryObservation boundary120) (boundaryObservation boundary150) (boundaryObservation boundary3)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1573

namespace Seed1574

private theorem seed_lookup : canonicalSeed (⟨1574,by decide⟩ : ParentId)=(⟨1574,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1574,by decide⟩ : ProductId)=(⟨1574,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary19 : Boundary :=
  ⟨⟨0,by decide⟩,⟨9,by decide⟩,⟨6,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_19 : row (⟨19,by decide⟩ : BaseId)=boundary19 := rfl

private theorem history0 : parentHistory (⟨1574,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1574,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history0 boundary_80

private theorem history1 : parentHistory (⟨1574,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨98,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1574,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary98 :=
  observation_of_lookups _ _ _ _ history1 boundary_98

private theorem history2 : parentHistory (⟨1574,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1574,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
  observation_of_lookups _ _ _ _ history2 boundary_122

private theorem history3 : parentHistory (⟨1574,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨147,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1574,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary147 :=
  observation_of_lookups _ _ _ _ history3 boundary_147

private theorem history4 : parentHistory (⟨1574,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨19,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1574,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary19 :=
  observation_of_lookups _ _ _ _ history4 boundary_19

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary80) (boundaryObservation boundary98) (boundaryObservation boundary122) (boundaryObservation boundary147) (boundaryObservation boundary19)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1574 : RawSeedAt 1574 := by
  change RawSeedCertificate (⟨1574,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1574,by decide⟩ : ParentId) (⟨1574,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary80) (boundaryObservation boundary98) (boundaryObservation boundary122) (boundaryObservation boundary147) (boundaryObservation boundary19)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1574

namespace Seed1575

private theorem seed_lookup : canonicalSeed (⟨1575,by decide⟩ : ParentId)=(⟨1575,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1575,by decide⟩ : ProductId)=(⟨1575,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary25 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_25 : row (⟨25,by decide⟩ : BaseId)=boundary25 := rfl

private theorem history0 : parentHistory (⟨1575,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1575,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history0 boundary_80

private theorem history1 : parentHistory (⟨1575,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1575,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1575,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1575,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1575,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1575,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1575,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨25,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1575,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary25 :=
  observation_of_lookups _ _ _ _ history4 boundary_25

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1575 : RawSeedAt 1575 := by
  change RawSeedCertificate (⟨1575,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1575,by decide⟩ : ParentId) (⟨1575,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1575

namespace Seed1576

private theorem seed_lookup : canonicalSeed (⟨1576,by decide⟩ : ParentId)=(⟨1576,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1576,by decide⟩ : ProductId)=(⟨1576,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary26 : Boundary :=
  ⟨⟨0,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_26 : row (⟨26,by decide⟩ : BaseId)=boundary26 := rfl

private theorem history0 : parentHistory (⟨1576,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1576,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history0 boundary_80

private theorem history1 : parentHistory (⟨1576,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1576,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1576,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1576,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1576,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1576,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1576,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨26,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1576,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary26 :=
  observation_of_lookups _ _ _ _ history4 boundary_26

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1576 : RawSeedAt 1576 := by
  change RawSeedCertificate (⟨1576,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1576,by decide⟩ : ParentId) (⟨1576,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1576

namespace Seed1577

private theorem seed_lookup : canonicalSeed (⟨1577,by decide⟩ : ParentId)=(⟨1577,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1577,by decide⟩ : ProductId)=(⟨1577,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary29 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_29 : row (⟨29,by decide⟩ : BaseId)=boundary29 := rfl

private theorem history0 : parentHistory (⟨1577,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1577,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history0 boundary_80

private theorem history1 : parentHistory (⟨1577,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1577,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1577,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1577,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1577,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1577,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1577,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨29,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1577,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary29 :=
  observation_of_lookups _ _ _ _ history4 boundary_29

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary141) (boundaryObservation boundary29)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1577 : RawSeedAt 1577 := by
  change RawSeedCertificate (⟨1577,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1577,by decide⟩ : ParentId) (⟨1577,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary141) (boundaryObservation boundary29)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1577

namespace Seed1578

private theorem seed_lookup : canonicalSeed (⟨1578,by decide⟩ : ParentId)=(⟨1578,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1578,by decide⟩ : ProductId)=(⟨1578,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary30 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_30 : row (⟨30,by decide⟩ : BaseId)=boundary30 := rfl

private theorem history0 : parentHistory (⟨1578,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1578,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history0 boundary_80

private theorem history1 : parentHistory (⟨1578,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1578,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1578,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1578,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1578,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1578,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1578,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨30,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1578,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary30 :=
  observation_of_lookups _ _ _ _ history4 boundary_30

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary141) (boundaryObservation boundary30)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1578 : RawSeedAt 1578 := by
  change RawSeedCertificate (⟨1578,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1578,by decide⟩ : ParentId) (⟨1578,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary141) (boundaryObservation boundary30)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1578

namespace Seed1579

private theorem seed_lookup : canonicalSeed (⟨1579,by decide⟩ : ParentId)=(⟨1579,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1579,by decide⟩ : ProductId)=(⟨1579,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary35 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_35 : row (⟨35,by decide⟩ : BaseId)=boundary35 := rfl

private theorem history0 : parentHistory (⟨1579,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1579,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history0 boundary_80

private theorem history1 : parentHistory (⟨1579,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1579,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1579,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1579,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1579,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1579,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1579,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨35,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1579,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary35 :=
  observation_of_lookups _ _ _ _ history4 boundary_35

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary143) (boundaryObservation boundary35)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1579 : RawSeedAt 1579 := by
  change RawSeedCertificate (⟨1579,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1579,by decide⟩ : ParentId) (⟨1579,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary143) (boundaryObservation boundary35)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1579

namespace Seed1580

private theorem seed_lookup : canonicalSeed (⟨1580,by decide⟩ : ParentId)=(⟨1580,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1580,by decide⟩ : ProductId)=(⟨1580,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary36 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_36 : row (⟨36,by decide⟩ : BaseId)=boundary36 := rfl

private theorem history0 : parentHistory (⟨1580,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1580,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history0 boundary_80

private theorem history1 : parentHistory (⟨1580,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1580,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1580,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1580,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1580,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1580,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1580,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨36,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1580,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary36 :=
  observation_of_lookups _ _ _ _ history4 boundary_36

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary143) (boundaryObservation boundary36)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1580 : RawSeedAt 1580 := by
  change RawSeedCertificate (⟨1580,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1580,by decide⟩ : ParentId) (⟨1580,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary143) (boundaryObservation boundary36)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1580

namespace Seed1581

private theorem seed_lookup : canonicalSeed (⟨1581,by decide⟩ : ParentId)=(⟨1581,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1581,by decide⟩ : ProductId)=(⟨1581,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary29 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_29 : row (⟨29,by decide⟩ : BaseId)=boundary29 := rfl

private theorem history0 : parentHistory (⟨1581,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1581,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history0 boundary_80

private theorem history1 : parentHistory (⟨1581,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1581,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1581,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1581,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1581,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1581,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1581,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨29,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1581,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary29 :=
  observation_of_lookups _ _ _ _ history4 boundary_29

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary29)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1581 : RawSeedAt 1581 := by
  change RawSeedCertificate (⟨1581,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1581,by decide⟩ : ParentId) (⟨1581,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary29)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1581

namespace Seed1582

private theorem seed_lookup : canonicalSeed (⟨1582,by decide⟩ : ParentId)=(⟨1582,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1582,by decide⟩ : ProductId)=(⟨1582,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary30 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_30 : row (⟨30,by decide⟩ : BaseId)=boundary30 := rfl

private theorem history0 : parentHistory (⟨1582,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1582,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history0 boundary_80

private theorem history1 : parentHistory (⟨1582,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1582,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1582,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1582,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1582,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1582,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1582,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨30,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1582,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary30 :=
  observation_of_lookups _ _ _ _ history4 boundary_30

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary30)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1582 : RawSeedAt 1582 := by
  change RawSeedCertificate (⟨1582,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1582,by decide⟩ : ParentId) (⟨1582,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary30)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1582

namespace Seed1583

private theorem seed_lookup : canonicalSeed (⟨1583,by decide⟩ : ParentId)=(⟨1583,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1583,by decide⟩ : ProductId)=(⟨1583,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary35 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_35 : row (⟨35,by decide⟩ : BaseId)=boundary35 := rfl

private theorem history0 : parentHistory (⟨1583,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨80,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1583,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary80 :=
  observation_of_lookups _ _ _ _ history0 boundary_80

private theorem history1 : parentHistory (⟨1583,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1583,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1583,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1583,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1583,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1583,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1583,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨35,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1583,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary35 :=
  observation_of_lookups _ _ _ _ history4 boundary_35

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary35)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1583 : RawSeedAt 1583 := by
  change RawSeedCertificate (⟨1583,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1583,by decide⟩ : ParentId) (⟨1583,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary80) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary35)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1583

theorem certified : SeedBlock 98 := by
  change ∀ i : Fin 16, RawSeedAt (1568+i.val)
  exact Fin.cases (Seed1568.seed_at_1568)
    (Fin.cases (Seed1569.seed_at_1569)
    (Fin.cases (Seed1570.seed_at_1570)
    (Fin.cases (Seed1571.seed_at_1571)
    (Fin.cases (Seed1572.seed_at_1572)
    (Fin.cases (Seed1573.seed_at_1573)
    (Fin.cases (Seed1574.seed_at_1574)
    (Fin.cases (Seed1575.seed_at_1575)
    (Fin.cases (Seed1576.seed_at_1576)
    (Fin.cases (Seed1577.seed_at_1577)
    (Fin.cases (Seed1578.seed_at_1578)
    (Fin.cases (Seed1579.seed_at_1579)
    (Fin.cases (Seed1580.seed_at_1580)
    (Fin.cases (Seed1581.seed_at_1581)
    (Fin.cases (Seed1582.seed_at_1582)
    (Fin.cases (Seed1583.seed_at_1583)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block098.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block098

import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block107

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed1712

private theorem seed_lookup : canonicalSeed (⟨1712,by decide⟩ : ParentId)=(⟨1712,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1712,by decide⟩ : ProductId)=(⟨1712,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1712,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1712,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1712,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1712,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1712,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1712,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1712,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨145,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1712,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary145 :=
  observation_of_lookups _ _ _ _ history3 boundary_145

private theorem history4 : parentHistory (⟨1712,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨33,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1712,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary33 :=
  observation_of_lookups _ _ _ _ history4 boundary_33

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary33)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1712 : RawSeedAt 1712 := by
  change RawSeedCertificate (⟨1712,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1712,by decide⟩ : ParentId) (⟨1712,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary33)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1712

namespace Seed1713

private theorem seed_lookup : canonicalSeed (⟨1713,by decide⟩ : ParentId)=(⟨1713,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1713,by decide⟩ : ProductId)=(⟨1713,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1713,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1713,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1713,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1713,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1713,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1713,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1713,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨145,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1713,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary145 :=
  observation_of_lookups _ _ _ _ history3 boundary_145

private theorem history4 : parentHistory (⟨1713,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨34,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1713,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary34 :=
  observation_of_lookups _ _ _ _ history4 boundary_34

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary34)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1713 : RawSeedAt 1713 := by
  change RawSeedCertificate (⟨1713,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1713,by decide⟩ : ParentId) (⟨1713,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145) (boundaryObservation boundary34)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1713

namespace Seed1714

private theorem seed_lookup : canonicalSeed (⟨1714,by decide⟩ : ParentId)=(⟨1714,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1714,by decide⟩ : ProductId)=(⟨1714,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary84 : Boundary :=
  ⟨⟨2,by decide⟩,⟨13,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_84 : row (⟨84,by decide⟩ : BaseId)=boundary84 := rfl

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

private theorem history0 : parentHistory (⟨1714,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨84,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1714,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary84 :=
  observation_of_lookups _ _ _ _ history0 boundary_84

private theorem history1 : parentHistory (⟨1714,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1714,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history1 boundary_105

private theorem history2 : parentHistory (⟨1714,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1714,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history2 boundary_119

private theorem history3 : parentHistory (⟨1714,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨149,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1714,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary149 :=
  observation_of_lookups _ _ _ _ history3 boundary_149

private theorem history4 : parentHistory (⟨1714,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨20,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1714,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary20 :=
  observation_of_lookups _ _ _ _ history4 boundary_20

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary149) (boundaryObservation boundary20)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1714 : RawSeedAt 1714 := by
  change RawSeedCertificate (⟨1714,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1714,by decide⟩ : ParentId) (⟨1714,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary84) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary149) (boundaryObservation boundary20)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1714

namespace Seed1715

private theorem seed_lookup : canonicalSeed (⟨1715,by decide⟩ : ParentId)=(⟨1715,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1715,by decide⟩ : ProductId)=(⟨1715,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary85 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_85 : row (⟨85,by decide⟩ : BaseId)=boundary85 := rfl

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

private theorem history0 : parentHistory (⟨1715,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨85,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1715,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary85 :=
  observation_of_lookups _ _ _ _ history0 boundary_85

private theorem history1 : parentHistory (⟨1715,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1715,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1715,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1715,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1715,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1715,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1715,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨25,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1715,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary25 :=
  observation_of_lookups _ _ _ _ history4 boundary_25

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary85) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1715 : RawSeedAt 1715 := by
  change RawSeedCertificate (⟨1715,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1715,by decide⟩ : ParentId) (⟨1715,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary85) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1715

namespace Seed1716

private theorem seed_lookup : canonicalSeed (⟨1716,by decide⟩ : ParentId)=(⟨1716,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1716,by decide⟩ : ProductId)=(⟨1716,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary85 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_85 : row (⟨85,by decide⟩ : BaseId)=boundary85 := rfl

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

private theorem history0 : parentHistory (⟨1716,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨85,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1716,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary85 :=
  observation_of_lookups _ _ _ _ history0 boundary_85

private theorem history1 : parentHistory (⟨1716,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1716,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1716,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1716,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1716,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1716,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1716,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨26,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1716,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary26 :=
  observation_of_lookups _ _ _ _ history4 boundary_26

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary85) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1716 : RawSeedAt 1716 := by
  change RawSeedCertificate (⟨1716,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1716,by decide⟩ : ParentId) (⟨1716,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary85) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1716

namespace Seed1717

private theorem seed_lookup : canonicalSeed (⟨1717,by decide⟩ : ParentId)=(⟨1717,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1717,by decide⟩ : ProductId)=(⟨1717,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary85 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_85 : row (⟨85,by decide⟩ : BaseId)=boundary85 := rfl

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

private theorem history0 : parentHistory (⟨1717,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨85,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1717,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary85 :=
  observation_of_lookups _ _ _ _ history0 boundary_85

private theorem history1 : parentHistory (⟨1717,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1717,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1717,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1717,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1717,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1717,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1717,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨29,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1717,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary29 :=
  observation_of_lookups _ _ _ _ history4 boundary_29

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary85) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary29)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1717 : RawSeedAt 1717 := by
  change RawSeedCertificate (⟨1717,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1717,by decide⟩ : ParentId) (⟨1717,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary85) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary29)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1717

namespace Seed1718

private theorem seed_lookup : canonicalSeed (⟨1718,by decide⟩ : ParentId)=(⟨1718,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1718,by decide⟩ : ProductId)=(⟨1718,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary85 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_85 : row (⟨85,by decide⟩ : BaseId)=boundary85 := rfl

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

private theorem history0 : parentHistory (⟨1718,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨85,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1718,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary85 :=
  observation_of_lookups _ _ _ _ history0 boundary_85

private theorem history1 : parentHistory (⟨1718,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1718,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1718,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1718,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1718,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1718,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1718,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨30,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1718,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary30 :=
  observation_of_lookups _ _ _ _ history4 boundary_30

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary85) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary30)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1718 : RawSeedAt 1718 := by
  change RawSeedCertificate (⟨1718,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1718,by decide⟩ : ParentId) (⟨1718,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary85) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary30)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1718

namespace Seed1719

private theorem seed_lookup : canonicalSeed (⟨1719,by decide⟩ : ParentId)=(⟨1719,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1719,by decide⟩ : ProductId)=(⟨1719,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary85 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_85 : row (⟨85,by decide⟩ : BaseId)=boundary85 := rfl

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

private theorem history0 : parentHistory (⟨1719,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨85,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1719,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary85 :=
  observation_of_lookups _ _ _ _ history0 boundary_85

private theorem history1 : parentHistory (⟨1719,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1719,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1719,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1719,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1719,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1719,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1719,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨35,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1719,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary35 :=
  observation_of_lookups _ _ _ _ history4 boundary_35

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary85) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary35)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1719 : RawSeedAt 1719 := by
  change RawSeedCertificate (⟨1719,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1719,by decide⟩ : ParentId) (⟨1719,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary85) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary35)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1719

namespace Seed1720

private theorem seed_lookup : canonicalSeed (⟨1720,by decide⟩ : ParentId)=(⟨1720,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1720,by decide⟩ : ProductId)=(⟨1720,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary85 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_85 : row (⟨85,by decide⟩ : BaseId)=boundary85 := rfl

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

private theorem history0 : parentHistory (⟨1720,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨85,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1720,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary85 :=
  observation_of_lookups _ _ _ _ history0 boundary_85

private theorem history1 : parentHistory (⟨1720,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1720,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1720,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1720,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1720,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1720,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1720,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨36,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1720,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary36 :=
  observation_of_lookups _ _ _ _ history4 boundary_36

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary85) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary36)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1720 : RawSeedAt 1720 := by
  change RawSeedCertificate (⟨1720,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1720,by decide⟩ : ParentId) (⟨1720,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary85) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary36)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1720

namespace Seed1721

private theorem seed_lookup : canonicalSeed (⟨1721,by decide⟩ : ParentId)=(⟨1721,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1721,by decide⟩ : ProductId)=(⟨1721,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary85 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_85 : row (⟨85,by decide⟩ : BaseId)=boundary85 := rfl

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

private theorem history0 : parentHistory (⟨1721,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨85,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1721,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary85 :=
  observation_of_lookups _ _ _ _ history0 boundary_85

private theorem history1 : parentHistory (⟨1721,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1721,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1721,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1721,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history2 boundary_133

private theorem history3 : parentHistory (⟨1721,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1721,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history3 boundary_144

private theorem history4 : parentHistory (⟨1721,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨37,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1721,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary37 :=
  observation_of_lookups _ _ _ _ history4 boundary_37

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary85) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1721 : RawSeedAt 1721 := by
  change RawSeedCertificate (⟨1721,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1721,by decide⟩ : ParentId) (⟨1721,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary85) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1721

namespace Seed1722

private theorem seed_lookup : canonicalSeed (⟨1722,by decide⟩ : ParentId)=(⟨1722,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1722,by decide⟩ : ProductId)=(⟨1722,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary85 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_85 : row (⟨85,by decide⟩ : BaseId)=boundary85 := rfl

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

private theorem history0 : parentHistory (⟨1722,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨85,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1722,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary85 :=
  observation_of_lookups _ _ _ _ history0 boundary_85

private theorem history1 : parentHistory (⟨1722,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1722,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1722,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1722,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history2 boundary_133

private theorem history3 : parentHistory (⟨1722,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1722,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history3 boundary_144

private theorem history4 : parentHistory (⟨1722,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨38,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1722,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary38 :=
  observation_of_lookups _ _ _ _ history4 boundary_38

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary85) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1722 : RawSeedAt 1722 := by
  change RawSeedCertificate (⟨1722,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1722,by decide⟩ : ParentId) (⟨1722,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary85) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1722

namespace Seed1723

private theorem seed_lookup : canonicalSeed (⟨1723,by decide⟩ : ParentId)=(⟨1723,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1723,by decide⟩ : ProductId)=(⟨1723,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary85 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_85 : row (⟨85,by decide⟩ : BaseId)=boundary85 := rfl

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

private theorem history0 : parentHistory (⟨1723,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨85,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1723,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary85 :=
  observation_of_lookups _ _ _ _ history0 boundary_85

private theorem history1 : parentHistory (⟨1723,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1723,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1723,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1723,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history2 boundary_134

private theorem history3 : parentHistory (⟨1723,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1723,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history3 boundary_146

private theorem history4 : parentHistory (⟨1723,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨39,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1723,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary39 :=
  observation_of_lookups _ _ _ _ history4 boundary_39

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary85) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary39)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1723 : RawSeedAt 1723 := by
  change RawSeedCertificate (⟨1723,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1723,by decide⟩ : ParentId) (⟨1723,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary85) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary39)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1723

namespace Seed1724

private theorem seed_lookup : canonicalSeed (⟨1724,by decide⟩ : ParentId)=(⟨1724,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1724,by decide⟩ : ProductId)=(⟨1724,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary85 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_85 : row (⟨85,by decide⟩ : BaseId)=boundary85 := rfl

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

private theorem history0 : parentHistory (⟨1724,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨85,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1724,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary85 :=
  observation_of_lookups _ _ _ _ history0 boundary_85

private theorem history1 : parentHistory (⟨1724,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1724,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1724,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1724,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history2 boundary_134

private theorem history3 : parentHistory (⟨1724,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1724,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history3 boundary_146

private theorem history4 : parentHistory (⟨1724,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨40,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1724,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary40 :=
  observation_of_lookups _ _ _ _ history4 boundary_40

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary85) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary40)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1724 : RawSeedAt 1724 := by
  change RawSeedCertificate (⟨1724,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1724,by decide⟩ : ParentId) (⟨1724,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary85) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary40)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1724

namespace Seed1725

private theorem seed_lookup : canonicalSeed (⟨1725,by decide⟩ : ParentId)=(⟨1725,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1725,by decide⟩ : ProductId)=(⟨1725,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary86 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_86 : row (⟨86,by decide⟩ : BaseId)=boundary86 := rfl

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

private theorem history0 : parentHistory (⟨1725,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1725,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history0 boundary_86

private theorem history1 : parentHistory (⟨1725,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1725,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1725,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1725,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1725,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1725,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1725,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨25,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1725,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary25 :=
  observation_of_lookups _ _ _ _ history4 boundary_25

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary86) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1725 : RawSeedAt 1725 := by
  change RawSeedCertificate (⟨1725,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1725,by decide⟩ : ParentId) (⟨1725,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary86) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1725

namespace Seed1726

private theorem seed_lookup : canonicalSeed (⟨1726,by decide⟩ : ParentId)=(⟨1726,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1726,by decide⟩ : ProductId)=(⟨1726,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary86 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_86 : row (⟨86,by decide⟩ : BaseId)=boundary86 := rfl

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

private theorem history0 : parentHistory (⟨1726,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1726,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history0 boundary_86

private theorem history1 : parentHistory (⟨1726,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1726,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1726,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1726,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1726,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1726,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1726,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨26,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1726,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary26 :=
  observation_of_lookups _ _ _ _ history4 boundary_26

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary86) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1726 : RawSeedAt 1726 := by
  change RawSeedCertificate (⟨1726,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1726,by decide⟩ : ParentId) (⟨1726,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary86) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1726

namespace Seed1727

private theorem seed_lookup : canonicalSeed (⟨1727,by decide⟩ : ParentId)=(⟨1727,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1727,by decide⟩ : ProductId)=(⟨1727,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary86 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_86 : row (⟨86,by decide⟩ : BaseId)=boundary86 := rfl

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

private theorem history0 : parentHistory (⟨1727,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1727,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history0 boundary_86

private theorem history1 : parentHistory (⟨1727,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1727,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1727,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1727,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1727,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1727,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1727,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨29,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1727,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary29 :=
  observation_of_lookups _ _ _ _ history4 boundary_29

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary86) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary29)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1727 : RawSeedAt 1727 := by
  change RawSeedCertificate (⟨1727,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1727,by decide⟩ : ParentId) (⟨1727,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary86) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary29)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1727

theorem certified : SeedBlock 107 := by
  change ∀ i : Fin 16, RawSeedAt (1712+i.val)
  exact Fin.cases (Seed1712.seed_at_1712)
    (Fin.cases (Seed1713.seed_at_1713)
    (Fin.cases (Seed1714.seed_at_1714)
    (Fin.cases (Seed1715.seed_at_1715)
    (Fin.cases (Seed1716.seed_at_1716)
    (Fin.cases (Seed1717.seed_at_1717)
    (Fin.cases (Seed1718.seed_at_1718)
    (Fin.cases (Seed1719.seed_at_1719)
    (Fin.cases (Seed1720.seed_at_1720)
    (Fin.cases (Seed1721.seed_at_1721)
    (Fin.cases (Seed1722.seed_at_1722)
    (Fin.cases (Seed1723.seed_at_1723)
    (Fin.cases (Seed1724.seed_at_1724)
    (Fin.cases (Seed1725.seed_at_1725)
    (Fin.cases (Seed1726.seed_at_1726)
    (Fin.cases (Seed1727.seed_at_1727)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block107.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block107

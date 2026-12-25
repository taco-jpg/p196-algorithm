import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block108

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed1728

private theorem seed_lookup : canonicalSeed (⟨1728,by decide⟩ : ParentId)=(⟨1728,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1728,by decide⟩ : ProductId)=(⟨1728,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary30 : Boundary :=
  ⟨⟨0,by decide⟩,⟨13,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_30 : row (⟨30,by decide⟩ : BaseId)=boundary30 := rfl

private theorem history0 : parentHistory (⟨1728,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1728,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history0 boundary_86

private theorem history1 : parentHistory (⟨1728,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1728,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1728,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1728,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1728,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1728,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1728,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨30,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1728,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary30 :=
  observation_of_lookups _ _ _ _ history4 boundary_30

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary86) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary30)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1728 : RawSeedAt 1728 := by
  change RawSeedCertificate (⟨1728,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1728,by decide⟩ : ParentId) (⟨1728,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary86) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary30)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1728

namespace Seed1729

private theorem seed_lookup : canonicalSeed (⟨1729,by decide⟩ : ParentId)=(⟨1729,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1729,by decide⟩ : ProductId)=(⟨1729,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary86 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_86 : row (⟨86,by decide⟩ : BaseId)=boundary86 := rfl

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

private theorem history0 : parentHistory (⟨1729,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1729,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history0 boundary_86

private theorem history1 : parentHistory (⟨1729,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1729,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1729,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1729,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1729,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1729,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1729,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨35,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1729,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary35 :=
  observation_of_lookups _ _ _ _ history4 boundary_35

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary86) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary35)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1729 : RawSeedAt 1729 := by
  change RawSeedCertificate (⟨1729,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1729,by decide⟩ : ParentId) (⟨1729,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary86) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary35)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1729

namespace Seed1730

private theorem seed_lookup : canonicalSeed (⟨1730,by decide⟩ : ParentId)=(⟨1730,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1730,by decide⟩ : ProductId)=(⟨1730,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary86 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_86 : row (⟨86,by decide⟩ : BaseId)=boundary86 := rfl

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

private theorem history0 : parentHistory (⟨1730,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1730,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history0 boundary_86

private theorem history1 : parentHistory (⟨1730,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1730,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1730,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1730,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1730,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1730,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1730,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨36,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1730,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary36 :=
  observation_of_lookups _ _ _ _ history4 boundary_36

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary86) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary36)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1730 : RawSeedAt 1730 := by
  change RawSeedCertificate (⟨1730,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1730,by decide⟩ : ParentId) (⟨1730,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary86) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary36)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1730

namespace Seed1731

private theorem seed_lookup : canonicalSeed (⟨1731,by decide⟩ : ParentId)=(⟨1731,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1731,by decide⟩ : ProductId)=(⟨1731,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary86 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_86 : row (⟨86,by decide⟩ : BaseId)=boundary86 := rfl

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

private theorem history0 : parentHistory (⟨1731,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1731,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history0 boundary_86

private theorem history1 : parentHistory (⟨1731,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1731,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1731,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1731,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history2 boundary_133

private theorem history3 : parentHistory (⟨1731,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1731,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history3 boundary_144

private theorem history4 : parentHistory (⟨1731,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨37,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1731,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary37 :=
  observation_of_lookups _ _ _ _ history4 boundary_37

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1731 : RawSeedAt 1731 := by
  change RawSeedCertificate (⟨1731,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1731,by decide⟩ : ParentId) (⟨1731,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1731

namespace Seed1732

private theorem seed_lookup : canonicalSeed (⟨1732,by decide⟩ : ParentId)=(⟨1732,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1732,by decide⟩ : ProductId)=(⟨1732,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary86 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_86 : row (⟨86,by decide⟩ : BaseId)=boundary86 := rfl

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

private theorem history0 : parentHistory (⟨1732,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1732,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history0 boundary_86

private theorem history1 : parentHistory (⟨1732,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1732,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1732,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1732,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history2 boundary_133

private theorem history3 : parentHistory (⟨1732,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1732,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history3 boundary_144

private theorem history4 : parentHistory (⟨1732,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨38,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1732,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary38 :=
  observation_of_lookups _ _ _ _ history4 boundary_38

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1732 : RawSeedAt 1732 := by
  change RawSeedCertificate (⟨1732,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1732,by decide⟩ : ParentId) (⟨1732,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1732

namespace Seed1733

private theorem seed_lookup : canonicalSeed (⟨1733,by decide⟩ : ParentId)=(⟨1733,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1733,by decide⟩ : ProductId)=(⟨1733,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary86 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_86 : row (⟨86,by decide⟩ : BaseId)=boundary86 := rfl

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

private theorem history0 : parentHistory (⟨1733,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1733,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history0 boundary_86

private theorem history1 : parentHistory (⟨1733,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1733,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1733,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1733,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history2 boundary_134

private theorem history3 : parentHistory (⟨1733,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1733,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history3 boundary_146

private theorem history4 : parentHistory (⟨1733,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨39,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1733,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary39 :=
  observation_of_lookups _ _ _ _ history4 boundary_39

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary39)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1733 : RawSeedAt 1733 := by
  change RawSeedCertificate (⟨1733,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1733,by decide⟩ : ParentId) (⟨1733,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary39)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1733

namespace Seed1734

private theorem seed_lookup : canonicalSeed (⟨1734,by decide⟩ : ParentId)=(⟨1734,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1734,by decide⟩ : ProductId)=(⟨1734,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary86 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_86 : row (⟨86,by decide⟩ : BaseId)=boundary86 := rfl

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

private theorem history0 : parentHistory (⟨1734,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨86,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1734,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary86 :=
  observation_of_lookups _ _ _ _ history0 boundary_86

private theorem history1 : parentHistory (⟨1734,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1734,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1734,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1734,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history2 boundary_134

private theorem history3 : parentHistory (⟨1734,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1734,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history3 boundary_146

private theorem history4 : parentHistory (⟨1734,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨40,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1734,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary40 :=
  observation_of_lookups _ _ _ _ history4 boundary_40

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary40)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1734 : RawSeedAt 1734 := by
  change RawSeedCertificate (⟨1734,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1734,by decide⟩ : ParentId) (⟨1734,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary86) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary40)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1734

namespace Seed1735

private theorem seed_lookup : canonicalSeed (⟨1735,by decide⟩ : ParentId)=(⟨1735,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1735,by decide⟩ : ProductId)=(⟨1735,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary87 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_87 : row (⟨87,by decide⟩ : BaseId)=boundary87 := rfl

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

private theorem history0 : parentHistory (⟨1735,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨87,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1735,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary87 :=
  observation_of_lookups _ _ _ _ history0 boundary_87

private theorem history1 : parentHistory (⟨1735,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1735,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1735,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1735,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1735,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1735,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1735,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨25,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1735,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary25 :=
  observation_of_lookups _ _ _ _ history4 boundary_25

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary87) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1735 : RawSeedAt 1735 := by
  change RawSeedCertificate (⟨1735,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1735,by decide⟩ : ParentId) (⟨1735,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary87) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1735

namespace Seed1736

private theorem seed_lookup : canonicalSeed (⟨1736,by decide⟩ : ParentId)=(⟨1736,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1736,by decide⟩ : ProductId)=(⟨1736,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary87 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_87 : row (⟨87,by decide⟩ : BaseId)=boundary87 := rfl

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

private theorem history0 : parentHistory (⟨1736,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨87,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1736,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary87 :=
  observation_of_lookups _ _ _ _ history0 boundary_87

private theorem history1 : parentHistory (⟨1736,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1736,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1736,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1736,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1736,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1736,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1736,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨26,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1736,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary26 :=
  observation_of_lookups _ _ _ _ history4 boundary_26

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary87) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1736 : RawSeedAt 1736 := by
  change RawSeedCertificate (⟨1736,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1736,by decide⟩ : ParentId) (⟨1736,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary87) (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1736

namespace Seed1737

private theorem seed_lookup : canonicalSeed (⟨1737,by decide⟩ : ParentId)=(⟨1737,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1737,by decide⟩ : ProductId)=(⟨1737,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary87 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_87 : row (⟨87,by decide⟩ : BaseId)=boundary87 := rfl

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

private theorem history0 : parentHistory (⟨1737,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨87,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1737,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary87 :=
  observation_of_lookups _ _ _ _ history0 boundary_87

private theorem history1 : parentHistory (⟨1737,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1737,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1737,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1737,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1737,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1737,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1737,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨29,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1737,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary29 :=
  observation_of_lookups _ _ _ _ history4 boundary_29

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary87) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary29)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1737 : RawSeedAt 1737 := by
  change RawSeedCertificate (⟨1737,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1737,by decide⟩ : ParentId) (⟨1737,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary87) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary29)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1737

namespace Seed1738

private theorem seed_lookup : canonicalSeed (⟨1738,by decide⟩ : ParentId)=(⟨1738,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1738,by decide⟩ : ProductId)=(⟨1738,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary87 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_87 : row (⟨87,by decide⟩ : BaseId)=boundary87 := rfl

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

private theorem history0 : parentHistory (⟨1738,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨87,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1738,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary87 :=
  observation_of_lookups _ _ _ _ history0 boundary_87

private theorem history1 : parentHistory (⟨1738,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1738,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1738,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1738,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1738,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1738,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1738,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨30,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1738,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary30 :=
  observation_of_lookups _ _ _ _ history4 boundary_30

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary87) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary30)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1738 : RawSeedAt 1738 := by
  change RawSeedCertificate (⟨1738,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1738,by decide⟩ : ParentId) (⟨1738,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary87) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary30)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1738

namespace Seed1739

private theorem seed_lookup : canonicalSeed (⟨1739,by decide⟩ : ParentId)=(⟨1739,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1739,by decide⟩ : ProductId)=(⟨1739,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary87 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_87 : row (⟨87,by decide⟩ : BaseId)=boundary87 := rfl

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

private theorem history0 : parentHistory (⟨1739,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨87,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1739,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary87 :=
  observation_of_lookups _ _ _ _ history0 boundary_87

private theorem history1 : parentHistory (⟨1739,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1739,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1739,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1739,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1739,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1739,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1739,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨35,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1739,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary35 :=
  observation_of_lookups _ _ _ _ history4 boundary_35

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary87) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary35)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1739 : RawSeedAt 1739 := by
  change RawSeedCertificate (⟨1739,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1739,by decide⟩ : ParentId) (⟨1739,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary87) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary35)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1739

namespace Seed1740

private theorem seed_lookup : canonicalSeed (⟨1740,by decide⟩ : ParentId)=(⟨1740,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1740,by decide⟩ : ProductId)=(⟨1740,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary87 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_87 : row (⟨87,by decide⟩ : BaseId)=boundary87 := rfl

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

private theorem history0 : parentHistory (⟨1740,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨87,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1740,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary87 :=
  observation_of_lookups _ _ _ _ history0 boundary_87

private theorem history1 : parentHistory (⟨1740,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1740,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history1 boundary_101

private theorem history2 : parentHistory (⟨1740,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1740,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1740,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1740,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1740,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨36,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1740,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary36 :=
  observation_of_lookups _ _ _ _ history4 boundary_36

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary87) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary36)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1740 : RawSeedAt 1740 := by
  change RawSeedCertificate (⟨1740,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1740,by decide⟩ : ParentId) (⟨1740,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary87) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary36)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1740

namespace Seed1741

private theorem seed_lookup : canonicalSeed (⟨1741,by decide⟩ : ParentId)=(⟨1741,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1741,by decide⟩ : ProductId)=(⟨1741,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary87 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_87 : row (⟨87,by decide⟩ : BaseId)=boundary87 := rfl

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

private theorem history0 : parentHistory (⟨1741,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨87,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1741,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary87 :=
  observation_of_lookups _ _ _ _ history0 boundary_87

private theorem history1 : parentHistory (⟨1741,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1741,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1741,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1741,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history2 boundary_133

private theorem history3 : parentHistory (⟨1741,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1741,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history3 boundary_144

private theorem history4 : parentHistory (⟨1741,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨37,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1741,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary37 :=
  observation_of_lookups _ _ _ _ history4 boundary_37

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary87) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1741 : RawSeedAt 1741 := by
  change RawSeedCertificate (⟨1741,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1741,by decide⟩ : ParentId) (⟨1741,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary87) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1741

namespace Seed1742

private theorem seed_lookup : canonicalSeed (⟨1742,by decide⟩ : ParentId)=(⟨1742,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1742,by decide⟩ : ProductId)=(⟨1742,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary87 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_87 : row (⟨87,by decide⟩ : BaseId)=boundary87 := rfl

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

private theorem history0 : parentHistory (⟨1742,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨87,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1742,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary87 :=
  observation_of_lookups _ _ _ _ history0 boundary_87

private theorem history1 : parentHistory (⟨1742,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1742,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1742,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1742,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history2 boundary_133

private theorem history3 : parentHistory (⟨1742,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1742,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history3 boundary_144

private theorem history4 : parentHistory (⟨1742,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨38,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1742,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary38 :=
  observation_of_lookups _ _ _ _ history4 boundary_38

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary87) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1742 : RawSeedAt 1742 := by
  change RawSeedCertificate (⟨1742,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1742,by decide⟩ : ParentId) (⟨1742,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary87) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1742

namespace Seed1743

private theorem seed_lookup : canonicalSeed (⟨1743,by decide⟩ : ParentId)=(⟨1743,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1743,by decide⟩ : ProductId)=(⟨1743,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary87 : Boundary :=
  ⟨⟨2,by decide⟩,⟨14,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_87 : row (⟨87,by decide⟩ : BaseId)=boundary87 := rfl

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

private theorem history0 : parentHistory (⟨1743,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨87,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1743,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary87 :=
  observation_of_lookups _ _ _ _ history0 boundary_87

private theorem history1 : parentHistory (⟨1743,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1743,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history1 boundary_104

private theorem history2 : parentHistory (⟨1743,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1743,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history2 boundary_134

private theorem history3 : parentHistory (⟨1743,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1743,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history3 boundary_146

private theorem history4 : parentHistory (⟨1743,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨39,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1743,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary39 :=
  observation_of_lookups _ _ _ _ history4 boundary_39

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary87) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary39)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1743 : RawSeedAt 1743 := by
  change RawSeedCertificate (⟨1743,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1743,by decide⟩ : ParentId) (⟨1743,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary87) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary39)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1743

theorem certified : SeedBlock 108 := by
  change ∀ i : Fin 16, RawSeedAt (1728+i.val)
  exact Fin.cases (Seed1728.seed_at_1728)
    (Fin.cases (Seed1729.seed_at_1729)
    (Fin.cases (Seed1730.seed_at_1730)
    (Fin.cases (Seed1731.seed_at_1731)
    (Fin.cases (Seed1732.seed_at_1732)
    (Fin.cases (Seed1733.seed_at_1733)
    (Fin.cases (Seed1734.seed_at_1734)
    (Fin.cases (Seed1735.seed_at_1735)
    (Fin.cases (Seed1736.seed_at_1736)
    (Fin.cases (Seed1737.seed_at_1737)
    (Fin.cases (Seed1738.seed_at_1738)
    (Fin.cases (Seed1739.seed_at_1739)
    (Fin.cases (Seed1740.seed_at_1740)
    (Fin.cases (Seed1741.seed_at_1741)
    (Fin.cases (Seed1742.seed_at_1742)
    (Fin.cases (Seed1743.seed_at_1743)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block108.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block108

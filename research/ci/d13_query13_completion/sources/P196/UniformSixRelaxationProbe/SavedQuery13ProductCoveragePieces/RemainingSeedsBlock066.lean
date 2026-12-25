import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block066

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed1056

private theorem seed_lookup : canonicalSeed (⟨1056,by decide⟩ : ParentId)=(⟨1056,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1056,by decide⟩ : ProductId)=(⟨1056,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary55 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_55 : row (⟨55,by decide⟩ : BaseId)=boundary55 := rfl

private def boundary75 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_75 : row (⟨75,by decide⟩ : BaseId)=boundary75 := rfl

private def boundary101 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_101 : row (⟨101,by decide⟩ : BaseId)=boundary101 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private def boundary143 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_143 : row (⟨143,by decide⟩ : BaseId)=boundary143 := rfl

private theorem history0 : parentHistory (⟨1056,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨55,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1056,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary55 :=
  observation_of_lookups _ _ _ _ history0 boundary_55

private theorem history1 : parentHistory (⟨1056,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨75,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1056,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary75 :=
  observation_of_lookups _ _ _ _ history1 boundary_75

private theorem history2 : parentHistory (⟨1056,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1056,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history2 boundary_101

private theorem history3 : parentHistory (⟨1056,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1056,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history3 boundary_128

private theorem history4 : parentHistory (⟨1056,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1056,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history4 boundary_143

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary55) (boundaryObservation boundary75) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1056 : RawSeedAt 1056 := by
  change RawSeedCertificate (⟨1056,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1056,by decide⟩ : ParentId) (⟨1056,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary55) (boundaryObservation boundary75) (boundaryObservation boundary101) (boundaryObservation boundary128) (boundaryObservation boundary143)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1056

namespace Seed1057

private theorem seed_lookup : canonicalSeed (⟨1057,by decide⟩ : ParentId)=(⟨1057,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1057,by decide⟩ : ProductId)=(⟨1057,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary55 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_55 : row (⟨55,by decide⟩ : BaseId)=boundary55 := rfl

private def boundary75 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_75 : row (⟨75,by decide⟩ : BaseId)=boundary75 := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary144 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_144 : row (⟨144,by decide⟩ : BaseId)=boundary144 := rfl

private theorem history0 : parentHistory (⟨1057,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨55,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1057,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary55 :=
  observation_of_lookups _ _ _ _ history0 boundary_55

private theorem history1 : parentHistory (⟨1057,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨75,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1057,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary75 :=
  observation_of_lookups _ _ _ _ history1 boundary_75

private theorem history2 : parentHistory (⟨1057,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1057,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history2 boundary_104

private theorem history3 : parentHistory (⟨1057,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1057,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history3 boundary_133

private theorem history4 : parentHistory (⟨1057,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1057,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history4 boundary_144

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary55) (boundaryObservation boundary75) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1057 : RawSeedAt 1057 := by
  change RawSeedCertificate (⟨1057,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1057,by decide⟩ : ParentId) (⟨1057,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary55) (boundaryObservation boundary75) (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1057

namespace Seed1058

private theorem seed_lookup : canonicalSeed (⟨1058,by decide⟩ : ParentId)=(⟨1058,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1058,by decide⟩ : ProductId)=(⟨1058,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary55 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_55 : row (⟨55,by decide⟩ : BaseId)=boundary55 := rfl

private def boundary75 : Boundary :=
  ⟨⟨2,by decide⟩,⟨5,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_75 : row (⟨75,by decide⟩ : BaseId)=boundary75 := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private def boundary146 : Boundary :=
  ⟨⟨5,by decide⟩,⟨8,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_146 : row (⟨146,by decide⟩ : BaseId)=boundary146 := rfl

private theorem history0 : parentHistory (⟨1058,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨55,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1058,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary55 :=
  observation_of_lookups _ _ _ _ history0 boundary_55

private theorem history1 : parentHistory (⟨1058,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨75,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1058,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary75 :=
  observation_of_lookups _ _ _ _ history1 boundary_75

private theorem history2 : parentHistory (⟨1058,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1058,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history2 boundary_104

private theorem history3 : parentHistory (⟨1058,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1058,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history3 boundary_134

private theorem history4 : parentHistory (⟨1058,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1058,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history4 boundary_146

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary55) (boundaryObservation boundary75) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1058 : RawSeedAt 1058 := by
  change RawSeedCertificate (⟨1058,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1058,by decide⟩ : ParentId) (⟨1058,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary55) (boundaryObservation boundary75) (boundaryObservation boundary104) (boundaryObservation boundary134) (boundaryObservation boundary146)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1058

namespace Seed1059

private theorem seed_lookup : canonicalSeed (⟨1059,by decide⟩ : ParentId)=(⟨1059,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1059,by decide⟩ : ProductId)=(⟨1059,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary70 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_70 : row (⟨70,by decide⟩ : BaseId)=boundary70 := rfl

private def boundary99 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary148 : Boundary :=
  ⟨⟨5,by decide⟩,⟨9,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_148 : row (⟨148,by decide⟩ : BaseId)=boundary148 := rfl

private theorem history0 : parentHistory (⟨1059,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1059,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1059,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨70,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1059,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary70 :=
  observation_of_lookups _ _ _ _ history1 boundary_70

private theorem history2 : parentHistory (⟨1059,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨99,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1059,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary99 :=
  observation_of_lookups _ _ _ _ history2 boundary_99

private theorem history3 : parentHistory (⟨1059,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨123,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1059,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary123 :=
  observation_of_lookups _ _ _ _ history3 boundary_123

private theorem history4 : parentHistory (⟨1059,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨148,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1059,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary148 :=
  observation_of_lookups _ _ _ _ history4 boundary_148

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary99) (boundaryObservation boundary123) (boundaryObservation boundary148)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1059 : RawSeedAt 1059 := by
  change RawSeedCertificate (⟨1059,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1059,by decide⟩ : ParentId) (⟨1059,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary99) (boundaryObservation boundary123) (boundaryObservation boundary148)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1059

namespace Seed1060

private theorem seed_lookup : canonicalSeed (⟨1060,by decide⟩ : ParentId)=(⟨1060,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1060,by decide⟩ : ProductId)=(⟨1060,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary70 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_70 : row (⟨70,by decide⟩ : BaseId)=boundary70 := rfl

private def boundary99 : Boundary :=
  ⟨⟨3,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_99 : row (⟨99,by decide⟩ : BaseId)=boundary99 := rfl

private def boundary123 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_123 : row (⟨123,by decide⟩ : BaseId)=boundary123 := rfl

private def boundary151 : Boundary :=
  ⟨⟨5,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_151 : row (⟨151,by decide⟩ : BaseId)=boundary151 := rfl

private theorem history0 : parentHistory (⟨1060,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1060,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1060,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨70,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1060,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary70 :=
  observation_of_lookups _ _ _ _ history1 boundary_70

private theorem history2 : parentHistory (⟨1060,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨99,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1060,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary99 :=
  observation_of_lookups _ _ _ _ history2 boundary_99

private theorem history3 : parentHistory (⟨1060,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨123,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1060,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary123 :=
  observation_of_lookups _ _ _ _ history3 boundary_123

private theorem history4 : parentHistory (⟨1060,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨151,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1060,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary151 :=
  observation_of_lookups _ _ _ _ history4 boundary_151

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary99) (boundaryObservation boundary123) (boundaryObservation boundary151)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1060 : RawSeedAt 1060 := by
  change RawSeedCertificate (⟨1060,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1060,by decide⟩ : ParentId) (⟨1060,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary99) (boundaryObservation boundary123) (boundaryObservation boundary151)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1060

namespace Seed1061

private theorem seed_lookup : canonicalSeed (⟨1061,by decide⟩ : ParentId)=(⟨1061,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1061,by decide⟩ : ProductId)=(⟨1061,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary70 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_70 : row (⟨70,by decide⟩ : BaseId)=boundary70 := rfl

private def boundary102 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary154 : Boundary :=
  ⟨⟨5,by decide⟩,⟨12,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_154 : row (⟨154,by decide⟩ : BaseId)=boundary154 := rfl

private theorem history0 : parentHistory (⟨1061,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1061,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1061,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨70,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1061,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary70 :=
  observation_of_lookups _ _ _ _ history1 boundary_70

private theorem history2 : parentHistory (⟨1061,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1061,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history2 boundary_102

private theorem history3 : parentHistory (⟨1061,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨129,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1061,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary129 :=
  observation_of_lookups _ _ _ _ history3 boundary_129

private theorem history4 : parentHistory (⟨1061,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨154,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1061,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary154 :=
  observation_of_lookups _ _ _ _ history4 boundary_154

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary154)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1061 : RawSeedAt 1061 := by
  change RawSeedCertificate (⟨1061,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1061,by decide⟩ : ParentId) (⟨1061,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary154)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1061

namespace Seed1062

private theorem seed_lookup : canonicalSeed (⟨1062,by decide⟩ : ParentId)=(⟨1062,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1062,by decide⟩ : ProductId)=(⟨1062,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary70 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_70 : row (⟨70,by decide⟩ : BaseId)=boundary70 := rfl

private def boundary102 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary155 : Boundary :=
  ⟨⟨5,by decide⟩,⟨13,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_155 : row (⟨155,by decide⟩ : BaseId)=boundary155 := rfl

private theorem history0 : parentHistory (⟨1062,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1062,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1062,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨70,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1062,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary70 :=
  observation_of_lookups _ _ _ _ history1 boundary_70

private theorem history2 : parentHistory (⟨1062,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1062,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history2 boundary_102

private theorem history3 : parentHistory (⟨1062,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨129,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1062,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary129 :=
  observation_of_lookups _ _ _ _ history3 boundary_129

private theorem history4 : parentHistory (⟨1062,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨155,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1062,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary155 :=
  observation_of_lookups _ _ _ _ history4 boundary_155

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary155)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1062 : RawSeedAt 1062 := by
  change RawSeedCertificate (⟨1062,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1062,by decide⟩ : ParentId) (⟨1062,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary155)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1062

namespace Seed1063

private theorem seed_lookup : canonicalSeed (⟨1063,by decide⟩ : ParentId)=(⟨1063,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1063,by decide⟩ : ProductId)=(⟨1063,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary70 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_70 : row (⟨70,by decide⟩ : BaseId)=boundary70 := rfl

private def boundary102 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary156 : Boundary :=
  ⟨⟨5,by decide⟩,⟨14,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_156 : row (⟨156,by decide⟩ : BaseId)=boundary156 := rfl

private theorem history0 : parentHistory (⟨1063,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1063,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1063,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨70,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1063,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary70 :=
  observation_of_lookups _ _ _ _ history1 boundary_70

private theorem history2 : parentHistory (⟨1063,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1063,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history2 boundary_102

private theorem history3 : parentHistory (⟨1063,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨129,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1063,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary129 :=
  observation_of_lookups _ _ _ _ history3 boundary_129

private theorem history4 : parentHistory (⟨1063,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨156,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1063,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary156 :=
  observation_of_lookups _ _ _ _ history4 boundary_156

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary156)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1063 : RawSeedAt 1063 := by
  change RawSeedCertificate (⟨1063,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1063,by decide⟩ : ParentId) (⟨1063,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary156)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1063

namespace Seed1064

private theorem seed_lookup : canonicalSeed (⟨1064,by decide⟩ : ParentId)=(⟨1064,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1064,by decide⟩ : ProductId)=(⟨1064,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary70 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_70 : row (⟨70,by decide⟩ : BaseId)=boundary70 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary136 : Boundary :=
  ⟨⟨5,by decide⟩,⟨1,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_136 : row (⟨136,by decide⟩ : BaseId)=boundary136 := rfl

private theorem history0 : parentHistory (⟨1064,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1064,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1064,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨70,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1064,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary70 :=
  observation_of_lookups _ _ _ _ history1 boundary_70

private theorem history2 : parentHistory (⟨1064,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1064,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1064,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1064,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1064,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨136,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1064,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary136 :=
  observation_of_lookups _ _ _ _ history4 boundary_136

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1064 : RawSeedAt 1064 := by
  change RawSeedCertificate (⟨1064,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1064,by decide⟩ : ParentId) (⟨1064,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary136)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1064

namespace Seed1065

private theorem seed_lookup : canonicalSeed (⟨1065,by decide⟩ : ParentId)=(⟨1065,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1065,by decide⟩ : ProductId)=(⟨1065,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary70 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_70 : row (⟨70,by decide⟩ : BaseId)=boundary70 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary137 : Boundary :=
  ⟨⟨5,by decide⟩,⟨2,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_137 : row (⟨137,by decide⟩ : BaseId)=boundary137 := rfl

private theorem history0 : parentHistory (⟨1065,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1065,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1065,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨70,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1065,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary70 :=
  observation_of_lookups _ _ _ _ history1 boundary_70

private theorem history2 : parentHistory (⟨1065,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1065,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1065,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1065,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1065,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨137,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1065,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary137 :=
  observation_of_lookups _ _ _ _ history4 boundary_137

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1065 : RawSeedAt 1065 := by
  change RawSeedCertificate (⟨1065,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1065,by decide⟩ : ParentId) (⟨1065,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary137)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1065

namespace Seed1066

private theorem seed_lookup : canonicalSeed (⟨1066,by decide⟩ : ParentId)=(⟨1066,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1066,by decide⟩ : ProductId)=(⟨1066,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary70 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_70 : row (⟨70,by decide⟩ : BaseId)=boundary70 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary138 : Boundary :=
  ⟨⟨5,by decide⟩,⟨4,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_138 : row (⟨138,by decide⟩ : BaseId)=boundary138 := rfl

private theorem history0 : parentHistory (⟨1066,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1066,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1066,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨70,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1066,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary70 :=
  observation_of_lookups _ _ _ _ history1 boundary_70

private theorem history2 : parentHistory (⟨1066,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1066,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1066,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1066,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1066,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨138,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1066,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary138 :=
  observation_of_lookups _ _ _ _ history4 boundary_138

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1066 : RawSeedAt 1066 := by
  change RawSeedCertificate (⟨1066,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1066,by decide⟩ : ParentId) (⟨1066,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary138)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1066

namespace Seed1067

private theorem seed_lookup : canonicalSeed (⟨1067,by decide⟩ : ParentId)=(⟨1067,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1067,by decide⟩ : ProductId)=(⟨1067,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary70 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_70 : row (⟨70,by decide⟩ : BaseId)=boundary70 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary140 : Boundary :=
  ⟨⟨5,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_140 : row (⟨140,by decide⟩ : BaseId)=boundary140 := rfl

private theorem history0 : parentHistory (⟨1067,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1067,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1067,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨70,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1067,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary70 :=
  observation_of_lookups _ _ _ _ history1 boundary_70

private theorem history2 : parentHistory (⟨1067,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1067,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1067,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1067,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1067,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨140,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1067,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary140 :=
  observation_of_lookups _ _ _ _ history4 boundary_140

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1067 : RawSeedAt 1067 := by
  change RawSeedCertificate (⟨1067,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1067,by decide⟩ : ParentId) (⟨1067,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary140)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1067

namespace Seed1068

private theorem seed_lookup : canonicalSeed (⟨1068,by decide⟩ : ParentId)=(⟨1068,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1068,by decide⟩ : ProductId)=(⟨1068,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary70 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_70 : row (⟨70,by decide⟩ : BaseId)=boundary70 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary142 : Boundary :=
  ⟨⟨5,by decide⟩,⟨6,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_142 : row (⟨142,by decide⟩ : BaseId)=boundary142 := rfl

private theorem history0 : parentHistory (⟨1068,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1068,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1068,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨70,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1068,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary70 :=
  observation_of_lookups _ _ _ _ history1 boundary_70

private theorem history2 : parentHistory (⟨1068,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1068,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1068,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1068,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1068,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨142,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1068,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary142 :=
  observation_of_lookups _ _ _ _ history4 boundary_142

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1068 : RawSeedAt 1068 := by
  change RawSeedCertificate (⟨1068,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1068,by decide⟩ : ParentId) (⟨1068,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary142)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1068

namespace Seed1069

private theorem seed_lookup : canonicalSeed (⟨1069,by decide⟩ : ParentId)=(⟨1069,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1069,by decide⟩ : ProductId)=(⟨1069,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary70 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_70 : row (⟨70,by decide⟩ : BaseId)=boundary70 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary145 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_145 : row (⟨145,by decide⟩ : BaseId)=boundary145 := rfl

private theorem history0 : parentHistory (⟨1069,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1069,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1069,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨70,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1069,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary70 :=
  observation_of_lookups _ _ _ _ history1 boundary_70

private theorem history2 : parentHistory (⟨1069,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1069,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1069,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1069,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1069,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨145,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1069,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary145 :=
  observation_of_lookups _ _ _ _ history4 boundary_145

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1069 : RawSeedAt 1069 := by
  change RawSeedCertificate (⟨1069,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1069,by decide⟩ : ParentId) (⟨1069,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary145)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1069

namespace Seed1070

private theorem seed_lookup : canonicalSeed (⟨1070,by decide⟩ : ParentId)=(⟨1070,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1070,by decide⟩ : ProductId)=(⟨1070,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary70 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_70 : row (⟨70,by decide⟩ : BaseId)=boundary70 := rfl

private def boundary105 : Boundary :=
  ⟨⟨3,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_105 : row (⟨105,by decide⟩ : BaseId)=boundary105 := rfl

private def boundary119 : Boundary :=
  ⟨⟨4,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_119 : row (⟨119,by decide⟩ : BaseId)=boundary119 := rfl

private def boundary149 : Boundary :=
  ⟨⟨5,by decide⟩,⟨9,by decide⟩,⟨15,by decide⟩,⟨10,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_149 : row (⟨149,by decide⟩ : BaseId)=boundary149 := rfl

private theorem history0 : parentHistory (⟨1070,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1070,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1070,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨70,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1070,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary70 :=
  observation_of_lookups _ _ _ _ history1 boundary_70

private theorem history2 : parentHistory (⟨1070,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨105,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1070,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary105 :=
  observation_of_lookups _ _ _ _ history2 boundary_105

private theorem history3 : parentHistory (⟨1070,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨119,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1070,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary119 :=
  observation_of_lookups _ _ _ _ history3 boundary_119

private theorem history4 : parentHistory (⟨1070,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨149,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1070,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary149 :=
  observation_of_lookups _ _ _ _ history4 boundary_149

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary149)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1070 : RawSeedAt 1070 := by
  change RawSeedCertificate (⟨1070,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1070,by decide⟩ : ParentId) (⟨1070,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary70) (boundaryObservation boundary105) (boundaryObservation boundary119) (boundaryObservation boundary149)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1070

namespace Seed1071

private theorem seed_lookup : canonicalSeed (⟨1071,by decide⟩ : ParentId)=(⟨1071,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1071,by decide⟩ : ProductId)=(⟨1071,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary56 : Boundary :=
  ⟨⟨1,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_56 : row (⟨56,by decide⟩ : BaseId)=boundary56 := rfl

private def boundary71 : Boundary :=
  ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_71 : row (⟨71,by decide⟩ : BaseId)=boundary71 := rfl

private def boundary102 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary129 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_129 : row (⟨129,by decide⟩ : BaseId)=boundary129 := rfl

private def boundary154 : Boundary :=
  ⟨⟨5,by decide⟩,⟨12,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_154 : row (⟨154,by decide⟩ : BaseId)=boundary154 := rfl

private theorem history0 : parentHistory (⟨1071,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨56,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1071,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary56 :=
  observation_of_lookups _ _ _ _ history0 boundary_56

private theorem history1 : parentHistory (⟨1071,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨71,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1071,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary71 :=
  observation_of_lookups _ _ _ _ history1 boundary_71

private theorem history2 : parentHistory (⟨1071,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1071,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history2 boundary_102

private theorem history3 : parentHistory (⟨1071,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨129,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1071,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary129 :=
  observation_of_lookups _ _ _ _ history3 boundary_129

private theorem history4 : parentHistory (⟨1071,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨154,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1071,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary154 :=
  observation_of_lookups _ _ _ _ history4 boundary_154

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary154)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1071 : RawSeedAt 1071 := by
  change RawSeedCertificate (⟨1071,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1071,by decide⟩ : ParentId) (⟨1071,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary56) (boundaryObservation boundary71) (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary154)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1071

theorem certified : SeedBlock 66 := by
  change ∀ i : Fin 16, RawSeedAt (1056+i.val)
  exact Fin.cases (Seed1056.seed_at_1056)
    (Fin.cases (Seed1057.seed_at_1057)
    (Fin.cases (Seed1058.seed_at_1058)
    (Fin.cases (Seed1059.seed_at_1059)
    (Fin.cases (Seed1060.seed_at_1060)
    (Fin.cases (Seed1061.seed_at_1061)
    (Fin.cases (Seed1062.seed_at_1062)
    (Fin.cases (Seed1063.seed_at_1063)
    (Fin.cases (Seed1064.seed_at_1064)
    (Fin.cases (Seed1065.seed_at_1065)
    (Fin.cases (Seed1066.seed_at_1066)
    (Fin.cases (Seed1067.seed_at_1067)
    (Fin.cases (Seed1068.seed_at_1068)
    (Fin.cases (Seed1069.seed_at_1069)
    (Fin.cases (Seed1070.seed_at_1070)
    (Fin.cases (Seed1071.seed_at_1071)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block066.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block066

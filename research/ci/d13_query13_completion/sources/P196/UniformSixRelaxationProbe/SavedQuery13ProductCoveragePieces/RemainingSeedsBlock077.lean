import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block077

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed1232

private theorem seed_lookup : canonicalSeed (⟨1232,by decide⟩ : ParentId)=(⟨1232,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1232,by decide⟩ : ProductId)=(⟨1232,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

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

private theorem history0 : parentHistory (⟨1232,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1232,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1232,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨96,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1232,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary96 :=
  observation_of_lookups _ _ _ _ history1 boundary_96

private theorem history2 : parentHistory (⟨1232,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨120,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1232,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary120 :=
  observation_of_lookups _ _ _ _ history2 boundary_120

private theorem history3 : parentHistory (⟨1232,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨150,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1232,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary150 :=
  observation_of_lookups _ _ _ _ history3 boundary_150

private theorem history4 : parentHistory (⟨1232,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨3,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1232,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary3 :=
  observation_of_lookups _ _ _ _ history4 boundary_3

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary96) (boundaryObservation boundary120) (boundaryObservation boundary150) (boundaryObservation boundary3)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1232 : RawSeedAt 1232 := by
  change RawSeedCertificate (⟨1232,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1232,by decide⟩ : ParentId) (⟨1232,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary96) (boundaryObservation boundary120) (boundaryObservation boundary150) (boundaryObservation boundary3)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1232

namespace Seed1233

private theorem seed_lookup : canonicalSeed (⟨1233,by decide⟩ : ParentId)=(⟨1233,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1233,by decide⟩ : ProductId)=(⟨1233,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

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

private theorem history0 : parentHistory (⟨1233,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1233,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1233,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨98,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1233,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary98 :=
  observation_of_lookups _ _ _ _ history1 boundary_98

private theorem history2 : parentHistory (⟨1233,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨122,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1233,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary122 :=
  observation_of_lookups _ _ _ _ history2 boundary_122

private theorem history3 : parentHistory (⟨1233,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨147,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1233,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary147 :=
  observation_of_lookups _ _ _ _ history3 boundary_147

private theorem history4 : parentHistory (⟨1233,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨19,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1233,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary19 :=
  observation_of_lookups _ _ _ _ history4 boundary_19

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary98) (boundaryObservation boundary122) (boundaryObservation boundary147) (boundaryObservation boundary19)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1233 : RawSeedAt 1233 := by
  change RawSeedCertificate (⟨1233,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1233,by decide⟩ : ParentId) (⟨1233,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary98) (boundaryObservation boundary122) (boundaryObservation boundary147) (boundaryObservation boundary19)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1233

namespace Seed1234

private theorem seed_lookup : canonicalSeed (⟨1234,by decide⟩ : ParentId)=(⟨1234,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1234,by decide⟩ : ProductId)=(⟨1234,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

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

private theorem history0 : parentHistory (⟨1234,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1234,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1234,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1234,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1234,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1234,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1234,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1234,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1234,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨25,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1234,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary25 :=
  observation_of_lookups _ _ _ _ history4 boundary_25

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1234 : RawSeedAt 1234 := by
  change RawSeedCertificate (⟨1234,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1234,by decide⟩ : ParentId) (⟨1234,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary25)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1234

namespace Seed1235

private theorem seed_lookup : canonicalSeed (⟨1235,by decide⟩ : ParentId)=(⟨1235,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1235,by decide⟩ : ProductId)=(⟨1235,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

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

private theorem history0 : parentHistory (⟨1235,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1235,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1235,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1235,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1235,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1235,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1235,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1235,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history3 boundary_139

private theorem history4 : parentHistory (⟨1235,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨26,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1235,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary26 :=
  observation_of_lookups _ _ _ _ history4 boundary_26

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1235 : RawSeedAt 1235 := by
  change RawSeedCertificate (⟨1235,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1235,by decide⟩ : ParentId) (⟨1235,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1235

namespace Seed1236

private theorem seed_lookup : canonicalSeed (⟨1236,by decide⟩ : ParentId)=(⟨1236,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1236,by decide⟩ : ProductId)=(⟨1236,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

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

private theorem history0 : parentHistory (⟨1236,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1236,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1236,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1236,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1236,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1236,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1236,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1236,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1236,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨29,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1236,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary29 :=
  observation_of_lookups _ _ _ _ history4 boundary_29

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary141) (boundaryObservation boundary29)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1236 : RawSeedAt 1236 := by
  change RawSeedCertificate (⟨1236,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1236,by decide⟩ : ParentId) (⟨1236,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary141) (boundaryObservation boundary29)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1236

namespace Seed1237

private theorem seed_lookup : canonicalSeed (⟨1237,by decide⟩ : ParentId)=(⟨1237,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1237,by decide⟩ : ProductId)=(⟨1237,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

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

private theorem history0 : parentHistory (⟨1237,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1237,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1237,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1237,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1237,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1237,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1237,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1237,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1237,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨30,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1237,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary30 :=
  observation_of_lookups _ _ _ _ history4 boundary_30

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary141) (boundaryObservation boundary30)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1237 : RawSeedAt 1237 := by
  change RawSeedCertificate (⟨1237,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1237,by decide⟩ : ParentId) (⟨1237,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary141) (boundaryObservation boundary30)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1237

namespace Seed1238

private theorem seed_lookup : canonicalSeed (⟨1238,by decide⟩ : ParentId)=(⟨1238,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1238,by decide⟩ : ProductId)=(⟨1238,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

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

private theorem history0 : parentHistory (⟨1238,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1238,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1238,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1238,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1238,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1238,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1238,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1238,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1238,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨35,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1238,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary35 :=
  observation_of_lookups _ _ _ _ history4 boundary_35

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary143) (boundaryObservation boundary35)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1238 : RawSeedAt 1238 := by
  change RawSeedCertificate (⟨1238,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1238,by decide⟩ : ParentId) (⟨1238,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary143) (boundaryObservation boundary35)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1238

namespace Seed1239

private theorem seed_lookup : canonicalSeed (⟨1239,by decide⟩ : ParentId)=(⟨1239,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1239,by decide⟩ : ProductId)=(⟨1239,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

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

private theorem history0 : parentHistory (⟨1239,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1239,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1239,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1239,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1239,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1239,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history2 boundary_127

private theorem history3 : parentHistory (⟨1239,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1239,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1239,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨36,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1239,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary36 :=
  observation_of_lookups _ _ _ _ history4 boundary_36

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary143) (boundaryObservation boundary36)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1239 : RawSeedAt 1239 := by
  change RawSeedCertificate (⟨1239,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1239,by decide⟩ : ParentId) (⟨1239,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary127) (boundaryObservation boundary143) (boundaryObservation boundary36)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1239

namespace Seed1240

private theorem seed_lookup : canonicalSeed (⟨1240,by decide⟩ : ParentId)=(⟨1240,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1240,by decide⟩ : ProductId)=(⟨1240,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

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

private theorem history0 : parentHistory (⟨1240,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1240,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1240,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1240,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1240,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1240,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1240,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1240,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1240,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨29,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1240,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary29 :=
  observation_of_lookups _ _ _ _ history4 boundary_29

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary29)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1240 : RawSeedAt 1240 := by
  change RawSeedCertificate (⟨1240,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1240,by decide⟩ : ParentId) (⟨1240,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary29)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1240

namespace Seed1241

private theorem seed_lookup : canonicalSeed (⟨1241,by decide⟩ : ParentId)=(⟨1241,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1241,by decide⟩ : ProductId)=(⟨1241,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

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

private theorem history0 : parentHistory (⟨1241,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1241,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1241,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1241,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1241,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1241,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1241,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨141,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1241,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary141 :=
  observation_of_lookups _ _ _ _ history3 boundary_141

private theorem history4 : parentHistory (⟨1241,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨30,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1241,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary30 :=
  observation_of_lookups _ _ _ _ history4 boundary_30

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary30)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1241 : RawSeedAt 1241 := by
  change RawSeedCertificate (⟨1241,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1241,by decide⟩ : ParentId) (⟨1241,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary141) (boundaryObservation boundary30)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1241

namespace Seed1242

private theorem seed_lookup : canonicalSeed (⟨1242,by decide⟩ : ParentId)=(⟨1242,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1242,by decide⟩ : ProductId)=(⟨1242,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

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

private theorem history0 : parentHistory (⟨1242,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1242,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1242,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1242,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1242,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1242,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1242,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1242,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1242,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨35,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1242,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary35 :=
  observation_of_lookups _ _ _ _ history4 boundary_35

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary35)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1242 : RawSeedAt 1242 := by
  change RawSeedCertificate (⟨1242,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1242,by decide⟩ : ParentId) (⟨1242,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary35)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1242

namespace Seed1243

private theorem seed_lookup : canonicalSeed (⟨1243,by decide⟩ : ParentId)=(⟨1243,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1243,by decide⟩ : ProductId)=(⟨1243,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

private def boundary100 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_100 : row (⟨100,by decide⟩ : BaseId)=boundary100 := rfl

private def boundary128 : Boundary :=
  ⟨⟨4,by decide⟩,⟨15,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_128 : row (⟨128,by decide⟩ : BaseId)=boundary128 := rfl

private def boundary143 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨5,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_143 : row (⟨143,by decide⟩ : BaseId)=boundary143 := rfl

private def boundary36 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_36 : row (⟨36,by decide⟩ : BaseId)=boundary36 := rfl

private theorem history0 : parentHistory (⟨1243,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1243,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1243,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨100,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1243,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary100 :=
  observation_of_lookups _ _ _ _ history1 boundary_100

private theorem history2 : parentHistory (⟨1243,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨128,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1243,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary128 :=
  observation_of_lookups _ _ _ _ history2 boundary_128

private theorem history3 : parentHistory (⟨1243,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨143,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1243,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary143 :=
  observation_of_lookups _ _ _ _ history3 boundary_143

private theorem history4 : parentHistory (⟨1243,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨36,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1243,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary36 :=
  observation_of_lookups _ _ _ _ history4 boundary_36

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary36)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1243 : RawSeedAt 1243 := by
  change RawSeedCertificate (⟨1243,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1243,by decide⟩ : ParentId) (⟨1243,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary100) (boundaryObservation boundary128) (boundaryObservation boundary143) (boundaryObservation boundary36)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1243

namespace Seed1244

private theorem seed_lookup : canonicalSeed (⟨1244,by decide⟩ : ParentId)=(⟨1244,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1244,by decide⟩ : ProductId)=(⟨1244,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary144 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_144 : row (⟨144,by decide⟩ : BaseId)=boundary144 := rfl

private def boundary37 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_37 : row (⟨37,by decide⟩ : BaseId)=boundary37 := rfl

private theorem history0 : parentHistory (⟨1244,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1244,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1244,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1244,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history1 boundary_103

private theorem history2 : parentHistory (⟨1244,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1244,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history2 boundary_133

private theorem history3 : parentHistory (⟨1244,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1244,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history3 boundary_144

private theorem history4 : parentHistory (⟨1244,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨37,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1244,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary37 :=
  observation_of_lookups _ _ _ _ history4 boundary_37

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1244 : RawSeedAt 1244 := by
  change RawSeedCertificate (⟨1244,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1244,by decide⟩ : ParentId) (⟨1244,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1244

namespace Seed1245

private theorem seed_lookup : canonicalSeed (⟨1245,by decide⟩ : ParentId)=(⟨1245,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1245,by decide⟩ : ProductId)=(⟨1245,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary144 : Boundary :=
  ⟨⟨5,by decide⟩,⟨7,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_144 : row (⟨144,by decide⟩ : BaseId)=boundary144 := rfl

private def boundary38 : Boundary :=
  ⟨⟨0,by decide⟩,⟨15,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_38 : row (⟨38,by decide⟩ : BaseId)=boundary38 := rfl

private theorem history0 : parentHistory (⟨1245,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1245,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1245,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1245,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history1 boundary_103

private theorem history2 : parentHistory (⟨1245,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1245,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history2 boundary_133

private theorem history3 : parentHistory (⟨1245,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1245,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history3 boundary_144

private theorem history4 : parentHistory (⟨1245,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨38,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1245,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary38 :=
  observation_of_lookups _ _ _ _ history4 boundary_38

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1245 : RawSeedAt 1245 := by
  change RawSeedCertificate (⟨1245,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1245,by decide⟩ : ParentId) (⟨1245,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1245

namespace Seed1246

private theorem seed_lookup : canonicalSeed (⟨1246,by decide⟩ : ParentId)=(⟨1246,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1246,by decide⟩ : ProductId)=(⟨1246,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary146 : Boundary :=
  ⟨⟨5,by decide⟩,⟨8,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_146 : row (⟨146,by decide⟩ : BaseId)=boundary146 := rfl

private def boundary39 : Boundary :=
  ⟨⟨0,by decide⟩,⟨17,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_39 : row (⟨39,by decide⟩ : BaseId)=boundary39 := rfl

private theorem history0 : parentHistory (⟨1246,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1246,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1246,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1246,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history1 boundary_103

private theorem history2 : parentHistory (⟨1246,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1246,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history2 boundary_133

private theorem history3 : parentHistory (⟨1246,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1246,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history3 boundary_146

private theorem history4 : parentHistory (⟨1246,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨39,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1246,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary39 :=
  observation_of_lookups _ _ _ _ history4 boundary_39

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary146) (boundaryObservation boundary39)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1246 : RawSeedAt 1246 := by
  change RawSeedCertificate (⟨1246,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1246,by decide⟩ : ParentId) (⟨1246,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary146) (boundaryObservation boundary39)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1246

namespace Seed1247

private theorem seed_lookup : canonicalSeed (⟨1247,by decide⟩ : ParentId)=(⟨1247,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1247,by decide⟩ : ProductId)=(⟨1247,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary63 : Boundary :=
  ⟨⟨2,by decide⟩,⟨0,by decide⟩,⟨13,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_63 : row (⟨63,by decide⟩ : BaseId)=boundary63 := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary146 : Boundary :=
  ⟨⟨5,by decide⟩,⟨8,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_146 : row (⟨146,by decide⟩ : BaseId)=boundary146 := rfl

private def boundary40 : Boundary :=
  ⟨⟨0,by decide⟩,⟨17,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_40 : row (⟨40,by decide⟩ : BaseId)=boundary40 := rfl

private theorem history0 : parentHistory (⟨1247,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨63,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1247,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary63 :=
  observation_of_lookups _ _ _ _ history0 boundary_63

private theorem history1 : parentHistory (⟨1247,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1247,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history1 boundary_103

private theorem history2 : parentHistory (⟨1247,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1247,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history2 boundary_133

private theorem history3 : parentHistory (⟨1247,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1247,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history3 boundary_146

private theorem history4 : parentHistory (⟨1247,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨40,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1247,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary40 :=
  observation_of_lookups _ _ _ _ history4 boundary_40

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary63) (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary146) (boundaryObservation boundary40)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1247 : RawSeedAt 1247 := by
  change RawSeedCertificate (⟨1247,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1247,by decide⟩ : ParentId) (⟨1247,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary63) (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary146) (boundaryObservation boundary40)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1247

theorem certified : SeedBlock 77 := by
  change ∀ i : Fin 16, RawSeedAt (1232+i.val)
  exact Fin.cases (Seed1232.seed_at_1232)
    (Fin.cases (Seed1233.seed_at_1233)
    (Fin.cases (Seed1234.seed_at_1234)
    (Fin.cases (Seed1235.seed_at_1235)
    (Fin.cases (Seed1236.seed_at_1236)
    (Fin.cases (Seed1237.seed_at_1237)
    (Fin.cases (Seed1238.seed_at_1238)
    (Fin.cases (Seed1239.seed_at_1239)
    (Fin.cases (Seed1240.seed_at_1240)
    (Fin.cases (Seed1241.seed_at_1241)
    (Fin.cases (Seed1242.seed_at_1242)
    (Fin.cases (Seed1243.seed_at_1243)
    (Fin.cases (Seed1244.seed_at_1244)
    (Fin.cases (Seed1245.seed_at_1245)
    (Fin.cases (Seed1246.seed_at_1246)
    (Fin.cases (Seed1247.seed_at_1247)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block077.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block077

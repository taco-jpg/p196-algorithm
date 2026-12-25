import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Only missing original canonical seeds; the five saved observations and exact saved after-state remain explicit. No initial Entry or inherited-monitor interpretation is asserted. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block123

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Seed1968

private theorem seed_lookup : canonicalSeed (⟨1968,by decide⟩ : ParentId)=(⟨1968,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1968,by decide⟩ : ProductId)=(⟨1968,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary44 : Boundary :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_44 : row (⟨44,by decide⟩ : BaseId)=boundary44 := rfl

private theorem history0 : parentHistory (⟨1968,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1968,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history0 boundary_101

private theorem history1 : parentHistory (⟨1968,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1968,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history1 boundary_127

private theorem history2 : parentHistory (⟨1968,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1968,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history2 boundary_139

private theorem history3 : parentHistory (⟨1968,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨26,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1968,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary26 :=
  observation_of_lookups _ _ _ _ history3 boundary_26

private theorem history4 : parentHistory (⟨1968,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨44,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1968,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary44 :=
  observation_of_lookups _ _ _ _ history4 boundary_44

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26) (boundaryObservation boundary44)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1968 : RawSeedAt 1968 := by
  change RawSeedCertificate (⟨1968,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1968,by decide⟩ : ParentId) (⟨1968,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26) (boundaryObservation boundary44)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1968

namespace Seed1969

private theorem seed_lookup : canonicalSeed (⟨1969,by decide⟩ : ParentId)=(⟨1969,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1969,by decide⟩ : ProductId)=(⟨1969,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary45 : Boundary :=
  ⟨⟨1,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_45 : row (⟨45,by decide⟩ : BaseId)=boundary45 := rfl

private theorem history0 : parentHistory (⟨1969,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1969,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history0 boundary_101

private theorem history1 : parentHistory (⟨1969,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1969,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history1 boundary_127

private theorem history2 : parentHistory (⟨1969,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1969,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history2 boundary_139

private theorem history3 : parentHistory (⟨1969,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨26,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1969,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary26 :=
  observation_of_lookups _ _ _ _ history3 boundary_26

private theorem history4 : parentHistory (⟨1969,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨45,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1969,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary45 :=
  observation_of_lookups _ _ _ _ history4 boundary_45

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26) (boundaryObservation boundary45)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1969 : RawSeedAt 1969 := by
  change RawSeedCertificate (⟨1969,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1969,by decide⟩ : ParentId) (⟨1969,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26) (boundaryObservation boundary45)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1969

namespace Seed1970

private theorem seed_lookup : canonicalSeed (⟨1970,by decide⟩ : ParentId)=(⟨1970,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1970,by decide⟩ : ProductId)=(⟨1970,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary46 : Boundary :=
  ⟨⟨1,by decide⟩,⟨6,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_46 : row (⟨46,by decide⟩ : BaseId)=boundary46 := rfl

private theorem history0 : parentHistory (⟨1970,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1970,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history0 boundary_101

private theorem history1 : parentHistory (⟨1970,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1970,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history1 boundary_127

private theorem history2 : parentHistory (⟨1970,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1970,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history2 boundary_139

private theorem history3 : parentHistory (⟨1970,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨26,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1970,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary26 :=
  observation_of_lookups _ _ _ _ history3 boundary_26

private theorem history4 : parentHistory (⟨1970,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨46,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1970,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary46 :=
  observation_of_lookups _ _ _ _ history4 boundary_46

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26) (boundaryObservation boundary46)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1970 : RawSeedAt 1970 := by
  change RawSeedCertificate (⟨1970,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1970,by decide⟩ : ParentId) (⟨1970,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26) (boundaryObservation boundary46)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1970

namespace Seed1971

private theorem seed_lookup : canonicalSeed (⟨1971,by decide⟩ : ParentId)=(⟨1971,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1971,by decide⟩ : ProductId)=(⟨1971,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary49 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_49 : row (⟨49,by decide⟩ : BaseId)=boundary49 := rfl

private theorem history0 : parentHistory (⟨1971,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨101,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1971,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary101 :=
  observation_of_lookups _ _ _ _ history0 boundary_101

private theorem history1 : parentHistory (⟨1971,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨127,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1971,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary127 :=
  observation_of_lookups _ _ _ _ history1 boundary_127

private theorem history2 : parentHistory (⟨1971,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨139,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1971,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary139 :=
  observation_of_lookups _ _ _ _ history2 boundary_139

private theorem history3 : parentHistory (⟨1971,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨26,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1971,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary26 :=
  observation_of_lookups _ _ _ _ history3 boundary_26

private theorem history4 : parentHistory (⟨1971,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨49,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1971,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary49 :=
  observation_of_lookups _ _ _ _ history4 boundary_49

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26) (boundaryObservation boundary49)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1971 : RawSeedAt 1971 := by
  change RawSeedCertificate (⟨1971,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1971,by decide⟩ : ParentId) (⟨1971,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary101) (boundaryObservation boundary127) (boundaryObservation boundary139) (boundaryObservation boundary26) (boundaryObservation boundary49)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1971

namespace Seed1972

private theorem seed_lookup : canonicalSeed (⟨1972,by decide⟩ : ParentId)=(⟨1972,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1972,by decide⟩ : ProductId)=(⟨1972,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary47 : Boundary :=
  ⟨⟨1,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_47 : row (⟨47,by decide⟩ : BaseId)=boundary47 := rfl

private theorem history0 : parentHistory (⟨1972,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1972,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history0 boundary_102

private theorem history1 : parentHistory (⟨1972,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨129,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1972,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary129 :=
  observation_of_lookups _ _ _ _ history1 boundary_129

private theorem history2 : parentHistory (⟨1972,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨154,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1972,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary154 :=
  observation_of_lookups _ _ _ _ history2 boundary_154

private theorem history3 : parentHistory (⟨1972,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨14,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1972,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary14 :=
  observation_of_lookups _ _ _ _ history3 boundary_14

private theorem history4 : parentHistory (⟨1972,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨47,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1972,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary47 :=
  observation_of_lookups _ _ _ _ history4 boundary_47

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary154) (boundaryObservation boundary14) (boundaryObservation boundary47)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1972 : RawSeedAt 1972 := by
  change RawSeedCertificate (⟨1972,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1972,by decide⟩ : ParentId) (⟨1972,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary154) (boundaryObservation boundary14) (boundaryObservation boundary47)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1972

namespace Seed1973

private theorem seed_lookup : canonicalSeed (⟨1973,by decide⟩ : ParentId)=(⟨1973,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1973,by decide⟩ : ProductId)=(⟨1973,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private theorem history0 : parentHistory (⟨1973,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1973,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history0 boundary_102

private theorem history1 : parentHistory (⟨1973,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨129,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1973,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary129 :=
  observation_of_lookups _ _ _ _ history1 boundary_129

private theorem history2 : parentHistory (⟨1973,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨155,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1973,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary155 :=
  observation_of_lookups _ _ _ _ history2 boundary_155

private theorem history3 : parentHistory (⟨1973,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨17,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1973,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary17 :=
  observation_of_lookups _ _ _ _ history3 boundary_17

private theorem history4 : parentHistory (⟨1973,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1973,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history4 boundary_50

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary155) (boundaryObservation boundary17) (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1973 : RawSeedAt 1973 := by
  change RawSeedCertificate (⟨1973,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1973,by decide⟩ : ParentId) (⟨1973,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary102) (boundaryObservation boundary129) (boundaryObservation boundary155) (boundaryObservation boundary17) (boundaryObservation boundary50)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1973

namespace Seed1974

private theorem seed_lookup : canonicalSeed (⟨1974,by decide⟩ : ParentId)=(⟨1974,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1974,by decide⟩ : ProductId)=(⟨1974,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary102 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private def boundary154 : Boundary :=
  ⟨⟨5,by decide⟩,⟨12,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_154 : row (⟨154,by decide⟩ : BaseId)=boundary154 := rfl

private def boundary14 : Boundary :=
  ⟨⟨0,by decide⟩,⟨6,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_14 : row (⟨14,by decide⟩ : BaseId)=boundary14 := rfl

private def boundary47 : Boundary :=
  ⟨⟨1,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_47 : row (⟨47,by decide⟩ : BaseId)=boundary47 := rfl

private theorem history0 : parentHistory (⟨1974,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1974,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history0 boundary_102

private theorem history1 : parentHistory (⟨1974,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨130,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1974,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary130 :=
  observation_of_lookups _ _ _ _ history1 boundary_130

private theorem history2 : parentHistory (⟨1974,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨154,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1974,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary154 :=
  observation_of_lookups _ _ _ _ history2 boundary_154

private theorem history3 : parentHistory (⟨1974,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨14,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1974,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary14 :=
  observation_of_lookups _ _ _ _ history3 boundary_14

private theorem history4 : parentHistory (⟨1974,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨47,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1974,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary47 :=
  observation_of_lookups _ _ _ _ history4 boundary_47

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary102) (boundaryObservation boundary130) (boundaryObservation boundary154) (boundaryObservation boundary14) (boundaryObservation boundary47)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1974 : RawSeedAt 1974 := by
  change RawSeedCertificate (⟨1974,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1974,by decide⟩ : ParentId) (⟨1974,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary102) (boundaryObservation boundary130) (boundaryObservation boundary154) (boundaryObservation boundary14) (boundaryObservation boundary47)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1974

namespace Seed1975

private theorem seed_lookup : canonicalSeed (⟨1975,by decide⟩ : ParentId)=(⟨1975,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1975,by decide⟩ : ProductId)=(⟨1975,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary102 : Boundary :=
  ⟨⟨3,by decide⟩,⟨7,by decide⟩,⟨12,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_102 : row (⟨102,by decide⟩ : BaseId)=boundary102 := rfl

private def boundary130 : Boundary :=
  ⟨⟨4,by decide⟩,⟨16,by decide⟩,⟨5,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_130 : row (⟨130,by decide⟩ : BaseId)=boundary130 := rfl

private def boundary155 : Boundary :=
  ⟨⟨5,by decide⟩,⟨13,by decide⟩,⟨12,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_155 : row (⟨155,by decide⟩ : BaseId)=boundary155 := rfl

private def boundary17 : Boundary :=
  ⟨⟨0,by decide⟩,⟨8,by decide⟩,⟨6,by decide⟩,⟨2,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_17 : row (⟨17,by decide⟩ : BaseId)=boundary17 := rfl

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private theorem history0 : parentHistory (⟨1975,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨102,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1975,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary102 :=
  observation_of_lookups _ _ _ _ history0 boundary_102

private theorem history1 : parentHistory (⟨1975,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨130,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1975,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary130 :=
  observation_of_lookups _ _ _ _ history1 boundary_130

private theorem history2 : parentHistory (⟨1975,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨155,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1975,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary155 :=
  observation_of_lookups _ _ _ _ history2 boundary_155

private theorem history3 : parentHistory (⟨1975,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨17,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1975,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary17 :=
  observation_of_lookups _ _ _ _ history3 boundary_17

private theorem history4 : parentHistory (⟨1975,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1975,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history4 boundary_50

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary102) (boundaryObservation boundary130) (boundaryObservation boundary155) (boundaryObservation boundary17) (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1975 : RawSeedAt 1975 := by
  change RawSeedCertificate (⟨1975,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1975,by decide⟩ : ParentId) (⟨1975,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary102) (boundaryObservation boundary130) (boundaryObservation boundary155) (boundaryObservation boundary17) (boundaryObservation boundary50)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1975

namespace Seed1976

private theorem seed_lookup : canonicalSeed (⟨1976,by decide⟩ : ParentId)=(⟨1976,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1976,by decide⟩ : ProductId)=(⟨1976,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary47 : Boundary :=
  ⟨⟨1,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_47 : row (⟨47,by decide⟩ : BaseId)=boundary47 := rfl

private theorem history0 : parentHistory (⟨1976,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1976,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history0 boundary_103

private theorem history1 : parentHistory (⟨1976,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1976,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history1 boundary_133

private theorem history2 : parentHistory (⟨1976,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1976,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history2 boundary_144

private theorem history3 : parentHistory (⟨1976,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨37,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1976,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary37 :=
  observation_of_lookups _ _ _ _ history3 boundary_37

private theorem history4 : parentHistory (⟨1976,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨47,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1976,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary47 :=
  observation_of_lookups _ _ _ _ history4 boundary_47

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37) (boundaryObservation boundary47)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1976 : RawSeedAt 1976 := by
  change RawSeedCertificate (⟨1976,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1976,by decide⟩ : ParentId) (⟨1976,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37) (boundaryObservation boundary47)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1976

namespace Seed1977

private theorem seed_lookup : canonicalSeed (⟨1977,by decide⟩ : ParentId)=(⟨1977,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1977,by decide⟩ : ProductId)=(⟨1977,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary47 : Boundary :=
  ⟨⟨1,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_47 : row (⟨47,by decide⟩ : BaseId)=boundary47 := rfl

private theorem history0 : parentHistory (⟨1977,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1977,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history0 boundary_103

private theorem history1 : parentHistory (⟨1977,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1977,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history1 boundary_133

private theorem history2 : parentHistory (⟨1977,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1977,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history2 boundary_144

private theorem history3 : parentHistory (⟨1977,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨38,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1977,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary38 :=
  observation_of_lookups _ _ _ _ history3 boundary_38

private theorem history4 : parentHistory (⟨1977,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨47,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1977,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary47 :=
  observation_of_lookups _ _ _ _ history4 boundary_47

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38) (boundaryObservation boundary47)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1977 : RawSeedAt 1977 := by
  change RawSeedCertificate (⟨1977,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1977,by decide⟩ : ParentId) (⟨1977,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38) (boundaryObservation boundary47)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1977

namespace Seed1978

private theorem seed_lookup : canonicalSeed (⟨1978,by decide⟩ : ParentId)=(⟨1978,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1978,by decide⟩ : ProductId)=(⟨1978,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private theorem history0 : parentHistory (⟨1978,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1978,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history0 boundary_103

private theorem history1 : parentHistory (⟨1978,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1978,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history1 boundary_133

private theorem history2 : parentHistory (⟨1978,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1978,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history2 boundary_146

private theorem history3 : parentHistory (⟨1978,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨39,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1978,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary39 :=
  observation_of_lookups _ _ _ _ history3 boundary_39

private theorem history4 : parentHistory (⟨1978,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1978,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history4 boundary_50

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary146) (boundaryObservation boundary39) (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1978 : RawSeedAt 1978 := by
  change RawSeedCertificate (⟨1978,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1978,by decide⟩ : ParentId) (⟨1978,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary146) (boundaryObservation boundary39) (boundaryObservation boundary50)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1978

namespace Seed1979

private theorem seed_lookup : canonicalSeed (⟨1979,by decide⟩ : ParentId)=(⟨1979,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1979,by decide⟩ : ProductId)=(⟨1979,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private theorem history0 : parentHistory (⟨1979,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1979,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history0 boundary_103

private theorem history1 : parentHistory (⟨1979,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1979,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history1 boundary_133

private theorem history2 : parentHistory (⟨1979,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1979,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history2 boundary_146

private theorem history3 : parentHistory (⟨1979,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨40,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1979,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary40 :=
  observation_of_lookups _ _ _ _ history3 boundary_40

private theorem history4 : parentHistory (⟨1979,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1979,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history4 boundary_50

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary146) (boundaryObservation boundary40) (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1979 : RawSeedAt 1979 := by
  change RawSeedCertificate (⟨1979,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1979,by decide⟩ : ParentId) (⟨1979,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary103) (boundaryObservation boundary133) (boundaryObservation boundary146) (boundaryObservation boundary40) (boundaryObservation boundary50)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1979

namespace Seed1980

private theorem seed_lookup : canonicalSeed (⟨1980,by decide⟩ : ParentId)=(⟨1980,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1980,by decide⟩ : ProductId)=(⟨1980,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary103 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨4,by decide⟩,⟨12,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_103 : row (⟨103,by decide⟩ : BaseId)=boundary103 := rfl

private def boundary134 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_134 : row (⟨134,by decide⟩ : BaseId)=boundary134 := rfl

private def boundary146 : Boundary :=
  ⟨⟨5,by decide⟩,⟨8,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_146 : row (⟨146,by decide⟩ : BaseId)=boundary146 := rfl

private def boundary40 : Boundary :=
  ⟨⟨0,by decide⟩,⟨17,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_40 : row (⟨40,by decide⟩ : BaseId)=boundary40 := rfl

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private theorem history0 : parentHistory (⟨1980,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨103,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1980,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary103 :=
  observation_of_lookups _ _ _ _ history0 boundary_103

private theorem history1 : parentHistory (⟨1980,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨134,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1980,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary134 :=
  observation_of_lookups _ _ _ _ history1 boundary_134

private theorem history2 : parentHistory (⟨1980,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1980,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history2 boundary_146

private theorem history3 : parentHistory (⟨1980,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨40,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1980,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary40 :=
  observation_of_lookups _ _ _ _ history3 boundary_40

private theorem history4 : parentHistory (⟨1980,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1980,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history4 boundary_50

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary103) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary40) (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1980 : RawSeedAt 1980 := by
  change RawSeedCertificate (⟨1980,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1980,by decide⟩ : ParentId) (⟨1980,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary103) (boundaryObservation boundary134) (boundaryObservation boundary146) (boundaryObservation boundary40) (boundaryObservation boundary50)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1980

namespace Seed1981

private theorem seed_lookup : canonicalSeed (⟨1981,by decide⟩ : ParentId)=(⟨1981,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1981,by decide⟩ : ProductId)=(⟨1981,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary47 : Boundary :=
  ⟨⟨1,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_47 : row (⟨47,by decide⟩ : BaseId)=boundary47 := rfl

private theorem history0 : parentHistory (⟨1981,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1981,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history0 boundary_104

private theorem history1 : parentHistory (⟨1981,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1981,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history1 boundary_133

private theorem history2 : parentHistory (⟨1981,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1981,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history2 boundary_144

private theorem history3 : parentHistory (⟨1981,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨37,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1981,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary37 :=
  observation_of_lookups _ _ _ _ history3 boundary_37

private theorem history4 : parentHistory (⟨1981,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨47,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1981,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary47 :=
  observation_of_lookups _ _ _ _ history4 boundary_47

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37) (boundaryObservation boundary47)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1981 : RawSeedAt 1981 := by
  change RawSeedCertificate (⟨1981,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1981,by decide⟩ : ParentId) (⟨1981,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary37) (boundaryObservation boundary47)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1981

namespace Seed1982

private theorem seed_lookup : canonicalSeed (⟨1982,by decide⟩ : ParentId)=(⟨1982,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1982,by decide⟩ : ProductId)=(⟨1982,by decide⟩,⟨0,by decide⟩) := rfl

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

private def boundary47 : Boundary :=
  ⟨⟨1,by decide⟩,⟨6,by decide⟩,⟨12,by decide⟩,⟨8,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_47 : row (⟨47,by decide⟩ : BaseId)=boundary47 := rfl

private theorem history0 : parentHistory (⟨1982,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1982,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history0 boundary_104

private theorem history1 : parentHistory (⟨1982,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1982,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history1 boundary_133

private theorem history2 : parentHistory (⟨1982,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨144,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1982,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary144 :=
  observation_of_lookups _ _ _ _ history2 boundary_144

private theorem history3 : parentHistory (⟨1982,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨38,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1982,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary38 :=
  observation_of_lookups _ _ _ _ history3 boundary_38

private theorem history4 : parentHistory (⟨1982,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨47,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1982,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary47 :=
  observation_of_lookups _ _ _ _ history4 boundary_47

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38) (boundaryObservation boundary47)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1982 : RawSeedAt 1982 := by
  change RawSeedCertificate (⟨1982,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1982,by decide⟩ : ParentId) (⟨1982,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary144) (boundaryObservation boundary38) (boundaryObservation boundary47)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1982

namespace Seed1983

private theorem seed_lookup : canonicalSeed (⟨1983,by decide⟩ : ParentId)=(⟨1983,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨1983,by decide⟩ : ProductId)=(⟨1983,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary104 : Boundary :=
  ⟨⟨3,by decide⟩,⟨8,by decide⟩,⟨9,by decide⟩,⟨12,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_104 : row (⟨104,by decide⟩ : BaseId)=boundary104 := rfl

private def boundary133 : Boundary :=
  ⟨⟨4,by decide⟩,⟨17,by decide⟩,⟨9,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_133 : row (⟨133,by decide⟩ : BaseId)=boundary133 := rfl

private def boundary146 : Boundary :=
  ⟨⟨5,by decide⟩,⟨8,by decide⟩,⟨7,by decide⟩,⟨15,by decide⟩,⟨1,by decide⟩⟩
private theorem boundary_146 : row (⟨146,by decide⟩ : BaseId)=boundary146 := rfl

private def boundary39 : Boundary :=
  ⟨⟨0,by decide⟩,⟨17,by decide⟩,⟨15,by decide⟩,⟨11,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_39 : row (⟨39,by decide⟩ : BaseId)=boundary39 := rfl

private def boundary50 : Boundary :=
  ⟨⟨1,by decide⟩,⟨8,by decide⟩,⟨14,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private theorem boundary_50 : row (⟨50,by decide⟩ : BaseId)=boundary50 := rfl

private theorem history0 : parentHistory (⟨1983,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5)=(⟨104,by decide⟩ : BaseId) := rfl
private theorem observation0 : observe (parentHistory (⟨1983,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=boundaryObservation boundary104 :=
  observation_of_lookups _ _ _ _ history0 boundary_104

private theorem history1 : parentHistory (⟨1983,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5)=(⟨133,by decide⟩ : BaseId) := rfl
private theorem observation1 : observe (parentHistory (⟨1983,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=boundaryObservation boundary133 :=
  observation_of_lookups _ _ _ _ history1 boundary_133

private theorem history2 : parentHistory (⟨1983,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5)=(⟨146,by decide⟩ : BaseId) := rfl
private theorem observation2 : observe (parentHistory (⟨1983,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=boundaryObservation boundary146 :=
  observation_of_lookups _ _ _ _ history2 boundary_146

private theorem history3 : parentHistory (⟨1983,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5)=(⟨39,by decide⟩ : BaseId) := rfl
private theorem observation3 : observe (parentHistory (⟨1983,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=boundaryObservation boundary39 :=
  observation_of_lookups _ _ _ _ history3 boundary_39

private theorem history4 : parentHistory (⟨1983,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5)=(⟨50,by decide⟩ : BaseId) := rfl
private theorem observation4 : observe (parentHistory (⟨1983,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=boundaryObservation boundary50 :=
  observation_of_lookups _ _ _ _ history4 boundary_50

private theorem explicit_five_scan : fiveAfter (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary146) (boundaryObservation boundary39) (boundaryObservation boundary50)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_1983 : RawSeedAt 1983 := by
  change RawSeedCertificate (⟨1983,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨1983,by decide⟩ : ParentId) (⟨1983,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary104) (boundaryObservation boundary133) (boundaryObservation boundary146) (boundaryObservation boundary39) (boundaryObservation boundary50)
    (by decide) seed_lookup payload_lookup observation0 observation1 observation2 observation3 observation4 explicit_five_scan

end Seed1983

theorem certified : SeedBlock 123 := by
  change ∀ i : Fin 16, RawSeedAt (1968+i.val)
  exact Fin.cases (Seed1968.seed_at_1968)
    (Fin.cases (Seed1969.seed_at_1969)
    (Fin.cases (Seed1970.seed_at_1970)
    (Fin.cases (Seed1971.seed_at_1971)
    (Fin.cases (Seed1972.seed_at_1972)
    (Fin.cases (Seed1973.seed_at_1973)
    (Fin.cases (Seed1974.seed_at_1974)
    (Fin.cases (Seed1975.seed_at_1975)
    (Fin.cases (Seed1976.seed_at_1976)
    (Fin.cases (Seed1977.seed_at_1977)
    (Fin.cases (Seed1978.seed_at_1978)
    (Fin.cases (Seed1979.seed_at_1979)
    (Fin.cases (Seed1980.seed_at_1980)
    (Fin.cases (Seed1981.seed_at_1981)
    (Fin.cases (Seed1982.seed_at_1982)
    (Fin.cases (Seed1983.seed_at_1983)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block123.certified

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block123

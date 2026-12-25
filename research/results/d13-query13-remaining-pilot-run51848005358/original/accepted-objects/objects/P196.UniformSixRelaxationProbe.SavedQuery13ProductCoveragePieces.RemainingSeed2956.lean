import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Exact original last canonical seed. Every saved lookup is supplied separately;
the closed scan contains only the five explicitly recorded observations. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Seed2956

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem seed_lookup : canonicalSeed (⟨2956,by decide⟩ : ParentId)=
    (⟨2956,by decide⟩ : ProductId) := rfl
private theorem payload_lookup : productPayload (⟨2956,by decide⟩ : ProductId)=
    (⟨2956,by decide⟩,⟨0,by decide⟩) := rfl

private def boundary89 : Boundary :=
  ⟨⟨2,by decide⟩,⟨17,by decide⟩,⟨8,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩⟩
private def boundary109 : Boundary :=
  ⟨⟨3,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨16,by decide⟩,⟨1,by decide⟩⟩
private def boundary126 : Boundary :=
  ⟨⟨4,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨14,by decide⟩,⟨1,by decide⟩⟩
private def boundary148 : Boundary :=
  ⟨⟨5,by decide⟩,⟨9,by decide⟩,⟨10,by decide⟩,⟨10,by decide⟩,⟨1,by decide⟩⟩
private def boundary1 : Boundary :=
  ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,⟨1,by decide⟩⟩

private theorem boundary_89 : row (⟨89,by decide⟩ : BaseId)=boundary89 := rfl
private theorem boundary_109 : row (⟨109,by decide⟩ : BaseId)=boundary109 := rfl
private theorem boundary_126 : row (⟨126,by decide⟩ : BaseId)=boundary126 := rfl
private theorem boundary_148 : row (⟨148,by decide⟩ : BaseId)=boundary148 := rfl
private theorem boundary_1 : row (⟨1,by decide⟩ : BaseId)=boundary1 := rfl

private theorem history0 : parentHistory (⟨2956,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : Fin 5)=(⟨89,by decide⟩ : BaseId) := rfl
private theorem history1 : parentHistory (⟨2956,by decide⟩ : ParentId)
    (⟨1,by decide⟩ : Fin 5)=(⟨109,by decide⟩ : BaseId) := rfl
private theorem history2 : parentHistory (⟨2956,by decide⟩ : ParentId)
    (⟨2,by decide⟩ : Fin 5)=(⟨126,by decide⟩ : BaseId) := rfl
private theorem history3 : parentHistory (⟨2956,by decide⟩ : ParentId)
    (⟨3,by decide⟩ : Fin 5)=(⟨148,by decide⟩ : BaseId) := rfl
private theorem history4 : parentHistory (⟨2956,by decide⟩ : ParentId)
    (⟨4,by decide⟩ : Fin 5)=(⟨1,by decide⟩ : BaseId) := rfl

private theorem observation0 :
    observe (parentHistory (⟨2956,by decide⟩ : ParentId) (⟨0,by decide⟩ : Fin 5))=
      boundaryObservation boundary89 :=
  observation_of_lookups _ _ _ _ history0 boundary_89
private theorem observation1 :
    observe (parentHistory (⟨2956,by decide⟩ : ParentId) (⟨1,by decide⟩ : Fin 5))=
      boundaryObservation boundary109 :=
  observation_of_lookups _ _ _ _ history1 boundary_109
private theorem observation2 :
    observe (parentHistory (⟨2956,by decide⟩ : ParentId) (⟨2,by decide⟩ : Fin 5))=
      boundaryObservation boundary126 :=
  observation_of_lookups _ _ _ _ history2 boundary_126
private theorem observation3 :
    observe (parentHistory (⟨2956,by decide⟩ : ParentId) (⟨3,by decide⟩ : Fin 5))=
      boundaryObservation boundary148 :=
  observation_of_lookups _ _ _ _ history3 boundary_148
private theorem observation4 :
    observe (parentHistory (⟨2956,by decide⟩ : ParentId) (⟨4,by decide⟩ : Fin 5))=
      boundaryObservation boundary1 :=
  observation_of_lookups _ _ _ _ history4 boundary_1

private theorem explicit_five_scan :
    fiveAfter (boundaryObservation boundary89) (boundaryObservation boundary109)
      (boundaryObservation boundary126) (boundaryObservation boundary148)
      (boundaryObservation boundary1)=(⟨0,by decide⟩ : PackedState) := by
  decide +kernel

theorem seed_at_2956 : RawSeedAt 2956 := by
  change RawSeedCertificate (⟨2956,by decide⟩ : ParentId)
  exact raw_seed_of_lookups (⟨2956,by decide⟩ : ParentId)
    (⟨2956,by decide⟩ : ProductId) (⟨0,by decide⟩ : PackedState)
    (boundaryObservation boundary89) (boundaryObservation boundary109)
    (boundaryObservation boundary126) (boundaryObservation boundary148)
    (boundaryObservation boundary1)
    (by decide) seed_lookup payload_lookup
    observation0 observation1 observation2 observation3 observation4 explicit_five_scan

#print axioms seed_at_2956

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Seed2956

import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Definitions

/-! Isolated original Seed0 canonical-table lookup.
This is a new proof candidate only; the failed16-seed source remains unchanged.
No monitor state, table entry, resource limit, or accepted dependency is changed. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedZeroCanonicalLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

#check canonicalSeed

theorem canonical_seed_zero :
    canonicalSeed (⟨0,by decide⟩ : ParentId) =
      (⟨0,by decide⟩ : ProductId) := by
  decide +kernel

#check canonical_seed_zero
#print axioms canonical_seed_zero

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedZeroCanonicalLookup

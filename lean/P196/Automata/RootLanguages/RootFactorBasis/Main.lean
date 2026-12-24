import P196.Automata.RootLanguages.RootFactorBasis.Cyclic

/-! Complete mathematical factor-basis theorem of Agent12RootFactorBasis.
The separate weighted necklace census is not a claim of this package. -/

namespace PaperRootFactorBasis

theorem complete_factor_basis : basis.length=13 ∧ basis.Nodup ∧
    (∀ w,MinimalDead w ↔ w∈basis) ∧
    (∀ w,¬Live w ↔ ∃ v,v∈basis ∧ v<:+:w) :=
  ⟨basis_cardinality.1,basis_cardinality.2,minimal_iff_basis,dead_iff_contains_basis⟩

theorem maximal_minimal_length :
    (∀ w,MinimalDead w → w.length≤12) ∧ ∃ w,MinimalDead w ∧ w.length=12 := by
  refine ⟨minimal_length_bound,?_,⟩
  refine ⟨[true,false,false,false,false,true,false,true,false,true,true,false],?_,rfl⟩
  exact (minimal_iff_basis _).mpr (by decide)

end PaperRootFactorBasis

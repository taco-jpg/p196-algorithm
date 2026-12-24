import P196.X07AdaptiveZeros.ThirdPredecessorSeedExclusion

/-! Small exact projections of the already accepted inverse-union data.
No inverse search or transition relation is recomputed. These facts expose
why the saved obstruction does not remove e764's four A/B head pairs.
The phase-four 196 word is a finite seed fact; the existing generic
trajectory theorem still requires its actual model binding. -/
namespace X07AdaptiveZeros.ThirdSeedExclusion
set_option Elab.async false

def inverseTwoPrefixes : List (List Nat) :=
  [[18,0],[18,9],[9,0],[4,10],[2,5],[1,2]]

private theorem inverse_two_prefixes_finite :
    ∀ p∈inverseUnion, p.take 2∈inverseTwoPrefixes := by decide

theorem inverse_union_two_prefix_mem (p : List Nat) (hp : p∈inverseUnion) :
    p.take 2∈inverseTwoPrefixes :=
  inverse_two_prefixes_finite p hp

theorem forced_AB_pair_not_in_inverse_union (p : List Nat)
    (hp : p.take 2∈[[2,15],[14,5],[14,14],[2,17]]) :
    p∉inverseUnion := by
  intro hu
  have hdisjoint : ∀ v∈inverseTwoPrefixes,
      v∉[[2,15],[14,5],[14,14],[2,17]] := by decide
  exact hdisjoint (p.take 2) (inverse_union_two_prefix_mem p hu) hp

theorem phase_four_196_pair_word_not_in_inverse_union :
    [4,11,14,11,4]∉inverseUnion := by decide

#print axioms inverse_union_two_prefix_mem
#print axioms forced_AB_pair_not_in_inverse_union
#print axioms phase_four_196_pair_word_not_in_inverse_union
end X07AdaptiveZeros.ThirdSeedExclusion

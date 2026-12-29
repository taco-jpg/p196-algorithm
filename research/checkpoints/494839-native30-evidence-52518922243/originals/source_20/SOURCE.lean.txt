import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal53LowTwoCutIndexWitness
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false

/-- Literal finite prefix from the retained original12 diagnostic.
A fifth coefficient2 does not imply that the cut at index5 is zero.
This is not a capsB witness or an ordinary orbit claim. -/
theorem wrong_cut_premise_counterexample :
    ([12,10,5,6,2,15,9] : List Nat).getD 4 0=2 ∧
    highCarryAt [12,10,5,6,2,15,9] 0 4=0 ∧
    highCarryAt [12,10,5,6,2,15,9] 0 5=1 := by
  decide +kernel

#print axioms wrong_cut_premise_counterexample
end W20ScalarT240.Terminal53LowTwoCutIndexWitness

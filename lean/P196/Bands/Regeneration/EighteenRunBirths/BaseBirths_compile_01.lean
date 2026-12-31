import P196.Nondecimal.GeneralBase.OverflowBirths.BaseBirths

/-!
Compatibility entry point for the registered EighteenRunBirths project.

The public BaseBirths declarations are supplied by the canonical general-base
module imported above. This preserves the existing module path and its seven
registered endpoint axiom queries without duplicating their definitions or
proofs. The canonical source retains all original local statements and proofs.

These are one-step local birth classifications. No statement here asserts
persistence, ancestry, or an infinite reverse-and-add orbit.
-/
namespace BaseBirths

#print axioms localPair_eq_zero_iff
#print axioms localPair_eq_max_iff
#print axioms new_zero_iff
#print axioms new_max_iff
#print axioms mixed_carries_not_extreme
#print axioms births_have_interior_sources
#print axioms binary_extremes_swap

end BaseBirths

import P196.Orbit196.NongrowthWindows.NineOneIncoming.PrefixWitness

set_option autoImplicit false
set_option Elab.async false
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.RelaxedNinePrefixOneWitness

example :
    Admissible 18 predecessor ∧
    carry predecessor 18 = 0 ∧
    nextWidth predecessor 18 = 18 ∧
    (List.range 18).map (nextColumns predecessor 18) =
      [10,5,12,11,4,9,13,5,1,1,5,13,9,4,11,12,5,10] ∧
    carry (nextColumns predecessor 18) 18 = 1 := by
  exact admissible18_ninth_one_image

example :
    0 < (318312860068212812 : Nat) ∧
    Canonical 318312860068212812 inputDigits 18 ∧
    (∀ i, i < 18 → columnSum inputDigits 18 i = predecessor i) ∧
    Lychrel196.step 318312860068212812 = 536525720136426625 ∧
    Canonical (Lychrel196.step 318312860068212812)
      (output predecessor) 18 := by
  exact numeric_ninth_one_image

#print axioms P196.Direct196Nongrowth.RelaxedNinePrefixOneWitness.admissible18_ninth_one_image
#print axioms P196.Direct196Nongrowth.RelaxedNinePrefixOneWitness.numeric_ninth_one_image

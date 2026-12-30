import P196.Orbit196.NongrowthWindows.NineOneIncoming.IncomingWitness

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.RelaxedNinePrefixOneIncomingWitness

set_option autoImplicit false
set_option Elab.async false

example :
    Admissible 18 incoming ∧
    carry incoming 18 = 0 ∧
    nextWidth incoming 18 = 18 ∧
    (List.range 18).map (nextColumns incoming 18) =
      [5,2,16,5,2,4,16,12,0,0,12,16,4,2,5,16,2,5] :=
  admissible18_incoming_to_ninth_one_predecessor

example :
    0 < (120312860999999791 : Nat) ∧
    Canonical 120312860999999791 incomingDigits 18 ∧
    (∀ i, i < 18 → columnSum incomingDigits 18 i = incoming i) ∧
    Lychrel196.step 120312860999999791 = 318312860068212812 ∧
    Canonical (Lychrel196.step 120312860999999791)
      (output incoming) 18 :=
  numeric_incoming_to_ninth_one_predecessor

#print axioms P196.Direct196Nongrowth.RelaxedNinePrefixOneIncomingWitness.admissible18_incoming_to_ninth_one_predecessor
#print axioms P196.Direct196Nongrowth.RelaxedNinePrefixOneIncomingWitness.numeric_incoming_to_ninth_one_predecessor

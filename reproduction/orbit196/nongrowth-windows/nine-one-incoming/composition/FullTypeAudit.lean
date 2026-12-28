import P196.Orbit196.NongrowthWindows.NineOneIncoming.Composition

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.RelaxedNinePrefixOneIncomingWitness
open P196.Direct196Nongrowth.RelaxedNinePrefixOneWitness

example :
    Admissible 18 incoming ∧
    carry incoming 18 = 0 ∧
    nextWidth incoming 18 = 18 ∧
    (List.range 18).map (nextColumns incoming 18) = predecessorWord ∧
    Admissible 18 predecessor ∧
    carry predecessor 18 = 0 ∧
    nextWidth predecessor 18 = 18 ∧
    (List.range 18).map (nextColumns predecessor 18) =
      [10,5,12,11,4,9,13,5,1,1,5,13,9,4,11,12,5,10] ∧
    carry (nextColumns predecessor 18) 18 = 1 ∧
    0 < (120312860999999791 : Nat) ∧
    Canonical 120312860999999791 incomingDigits 18 ∧
    (∀ i, i < 18 → columnSum incomingDigits 18 i = incoming i) ∧
    Lychrel196.step 120312860999999791 = 318312860068212812 ∧
    Canonical (Lychrel196.step 120312860999999791) (output incoming) 18 ∧
    0 < (318312860068212812 : Nat) ∧
    Canonical 318312860068212812 inputDigits 18 ∧
    (∀ i, i < 18 → columnSum inputDigits 18 i = predecessor i) ∧
    Lychrel196.step 318312860068212812 = 536525720136426625 ∧
    Canonical (Lychrel196.step 318312860068212812) (output predecessor) 18 :=
  P196.Direct196Nongrowth.RelaxedNinePrefixOneTwoIncoming.complete_two_incoming_ninth_one_witness

#print axioms P196.Direct196Nongrowth.RelaxedNinePrefixOneTwoIncoming.complete_two_incoming_ninth_one_witness

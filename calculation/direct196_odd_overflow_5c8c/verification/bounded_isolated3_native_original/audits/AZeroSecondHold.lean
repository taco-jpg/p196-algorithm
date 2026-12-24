import P196.Direct196Overflow.AZeroSecondHold

namespace Direct196Overflow.AZeroSecondHold
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage
set_option autoImplicit false
set_option Elab.async false

-- Frozen complete expected type for Direct196Overflow.AZeroSecondHold.overflow_fifth_bound
example : ∀ (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (hg : DecimalDigits.carry q L = 1)
    (hq : q 3 = 2 ∨ q 3 = 11),
    nextColumns q L 4 ≤ 12 := @Direct196Overflow.AZeroSecondHold.overflow_fifth_bound
#check Direct196Overflow.AZeroSecondHold.overflow_fifth_bound
#print axioms Direct196Overflow.AZeroSecondHold.overflow_fifth_bound

-- Frozen complete expected type for Direct196Overflow.AZeroSecondHold.actual_8491414_impossible
example : ∀ (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [8,4,9,14,14]),
    False := @Direct196Overflow.AZeroSecondHold.actual_8491414_impossible
#check Direct196Overflow.AZeroSecondHold.actual_8491414_impossible
#print axioms Direct196Overflow.AZeroSecondHold.actual_8491414_impossible

-- Frozen complete expected type for Direct196Overflow.AZeroSecondHold.actual_initial_two_neutral_holds
example : ∀ (t L n finish : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 8) (h1 : columnSum d L 1 = 4)
    (hr : Route 1 (interval (columnSum d L) 2 (n + 3)) finish),
    columnSum d L 2 = 9 ∧ columnSum d L 3 = 9 := @Direct196Overflow.AZeroSecondHold.actual_initial_two_neutral_holds
#check Direct196Overflow.AZeroSecondHold.actual_initial_two_neutral_holds
#print axioms Direct196Overflow.AZeroSecondHold.actual_initial_two_neutral_holds

-- Frozen complete expected type for Direct196Overflow.AZeroSecondHold.previous_sixteen_nines_two_holds
example : ∀ (t L n : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 6 ≤ L) (hfit : n + 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 16)
    (hnine : ∀ j, j < n + 4 → columnSum d L (j + 1) = 9),
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) 4 = [8,4,9,9] ∧
      Route 1 (interval (columnSum e L) 2 (n + 3))
        (state (DecimalDigits.carry (columnSum e L) (2 + (n + 3)))
          (DecimalDigits.carry (columnSum e L) (L - (2 + (n + 3))))) ∧
      ∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i := @Direct196Overflow.AZeroSecondHold.previous_sixteen_nines_two_holds
#check Direct196Overflow.AZeroSecondHold.previous_sixteen_nines_two_holds
#print axioms Direct196Overflow.AZeroSecondHold.previous_sixteen_nines_two_holds

end Direct196Overflow.AZeroSecondHold

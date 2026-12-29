import P196.Direct196Nongrowth.Earlier000OneSixFourActual196

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000OneSixFourActual196

set_option autoImplicit false
set_option Elab.async false

example
    (t L : Nat) (p : Nat → Nat)
    (ht : 2 ≤ t)
    (hp : Canonical (orbit 196 t) p L)
    (hL : 3 ≤ L)
    (h0 : columnSum p L 0 = 1)
    (h1 : columnSum p L 1 = 6)
    (h2 : columnSum p L 2 = 4) :
    ∃ d K e J,
      Canonical (orbit 196 (t - 1)) d K ∧
      Canonical (orbit 196 (t - 2)) e J ∧
      3 ≤ K ∧ 3 ≤ J ∧
      let q := columnSum d K
      let s := columnSum e J
      L = K + 1 ∧ K = J ∧
      (∀ i, i < L → nextColumns q K i = columnSum p L i) ∧
      (∀ i, i < K → nextColumns s J i = q i) ∧
      (iterPairs s J 2).1 = L ∧
      (∀ i, i < L → (iterPairs s J 2).2 i = columnSum p L i) ∧
      (carry q K = 1 ∧ nextWidth q K = K + 1 ∧
       q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
       carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
       carry q (K - 1) = 1 ∧ carry q (K - 2) = 0 ∧
       carry q (K - 3) = 0) ∧
      (carry s J = 0 ∧ nextWidth s J = J ∧
       s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
       carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
       carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
       carry s (J - 3) = 1) :=
  actual196_one_six_four_two_predecessors t L p ht hp hL h0 h1 h2

#print axioms P196.Direct196Nongrowth.Earlier000OneSixFourActual196.actual196_one_six_four_two_predecessors

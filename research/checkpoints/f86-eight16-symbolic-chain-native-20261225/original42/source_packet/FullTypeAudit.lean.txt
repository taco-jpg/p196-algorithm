import P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false

example
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
      (columnSum d L 7 = 6 → columnSum d L 8 ≠ 7) ∧
      (columnSum d L 7 = 7 → columnSum d L 8 ≠ 5) ∧
      (columnSum d L 7 = 10 → columnSum d L 8 ≠ 10) ∧
      (columnSum d L 7 = 11 → columnSum d L 8 ≠ 9) ∧
      (columnSum d L 7 = 9 → columnSum d L 8 = 9 → columnSum d L 9 = 9) ∧
      (columnSum d L 7 = 10 → columnSum d L 8 = 17 → columnSum d L 9 = 9) :=
  P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility.actual196_0001000_ten_eighth_ninth_compatibility
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility.actual196_0001000_ten_eighth_ninth_compatibility

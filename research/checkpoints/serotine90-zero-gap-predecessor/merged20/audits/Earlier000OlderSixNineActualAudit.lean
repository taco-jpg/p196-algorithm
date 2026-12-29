import P196.Direct196Nongrowth.Earlier000OlderSixNineActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000OlderSixNineActual
set_option autoImplicit false

example (t L epsilon : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hepsilon : epsilon ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 6)
    (h1 : columnSum d L 1 = 9)
    (h2 : columnSum d L 2 = 3+4*epsilon) :
    ∃ p K, Canonical (orbit 196 (t-1)) p K ∧
      Admissible K (columnSum p K) ∧ K+1 = L ∧ 5 ≤ K ∧
      nextWidth (columnSum p K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum p K) K i = columnSum d L i) ∧
      carry (columnSum p K) K = 1 :=
  actual196_six_nine_odd_third_incoming_grows
    t L epsilon d hL hepsilon hd h0 h1 h2

#print axioms P196.Direct196Nongrowth.Earlier000OlderSixNineActual.actual196_six_nine_odd_third_incoming_grows

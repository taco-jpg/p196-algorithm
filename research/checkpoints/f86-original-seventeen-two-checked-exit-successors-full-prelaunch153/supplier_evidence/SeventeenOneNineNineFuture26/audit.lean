import SeventeenOneNineNineFuture26

namespace P196.Research.SeventeenOneNineNineFuture26
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example
    (q b c v w z : Nat)
    (hqLo : 9 ≤ q) (hqHi : q ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hv : v = q % 10)
    (hw : w = (v + 1) % 10 + (v + b) % 10)
    (hz : z = (9 + (v + b) / 10) % 10)
    (hPrev : z % 10 + (z + (w + c) / 10) % 10 ≤ 9)
    (hNow : w % 10 + (w + c) % 10 ≤ 9) :
    q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16 :=
  nine_nine_next_filter q b c v w z hqLo hqHi hb hc hv hw hz hPrev hNow

#print axioms nine_nine_next_filter

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 27 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9) :
    q 26 = 9 ∨ q 26 = 14 ∨ q 26 = 15 ∨ q 26 = 16 :=
  one_nine_nine_future26_four_values q L hq hB hL hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25

#print axioms one_nine_nine_future26_four_values

end P196.Research.SeventeenOneNineNineFuture26

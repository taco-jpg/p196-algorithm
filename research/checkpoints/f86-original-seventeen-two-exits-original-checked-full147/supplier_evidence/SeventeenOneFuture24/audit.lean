import SeventeenOneFuture24

namespace P196.Research.SeventeenOneFuture24
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 25 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h18 : q 18 = 17) (h19 : q 19 = 16)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) :
    9 ≤ nextColumns q L 24 ∧
    nextColumns q L 24 = q 24 % 10 + 1 +
      (q 24 + carry q (L - 25)) / 10 :=
  seventeen_one_future24_lower q L hq hB hL hg hB0 hC0 hsmall h18 h19 h20 h21 h22 h23

#print axioms seventeen_one_future24_lower
end P196.Research.SeventeenOneFuture24

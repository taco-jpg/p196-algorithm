import SeventeenOneNineNineFuture25

namespace P196.Research.SeventeenOneNineNineFuture25
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 26 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9) :
    carry q (L - 25) = 1 ∧ carry q (L - 26) = 1 :=
  one_nine_nine_future25_forced_carries q L hq hB hL hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25

#print axioms one_nine_nine_future25_forced_carries
end P196.Research.SeventeenOneNineNineFuture25

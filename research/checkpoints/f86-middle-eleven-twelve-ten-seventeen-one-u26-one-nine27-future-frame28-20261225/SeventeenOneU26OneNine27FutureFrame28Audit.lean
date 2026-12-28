import SeventeenOneU26OneNine27FutureFrame28
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneU26OneNine27FutureFrame28
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 30 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9)
    (h26 : q 26 = 9) (h27 : q 27 = 16) :
    carry q 28 = 1 ∧ carry (nextColumns q L) 28 = 0 ∧
      carry (nextColumns (nextColumns q L) (L + 1)) 28 = 1 := future_low28 q L hq hB hL hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25 h26 h27
#print axioms P196.Research.SeventeenOneU26OneNine27FutureFrame28.future_low28

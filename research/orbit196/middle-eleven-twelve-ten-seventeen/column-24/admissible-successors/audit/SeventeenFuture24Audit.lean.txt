import SeventeenFuture24

open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenFuture24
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
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17) :
    q 23 ≠ 0 ∧
    (q 23 = 3 → q 24 ≠ 9) ∧
    (q 23 = 4 → ¬ (q 24 = 0 ∨ q 24 = 1 ∨ (14 ≤ q 24 ∧ q 24 ≤ 18))) ∧
    (q 23 = 13 → ¬ (2 ≤ q 24 ∧ q 24 ≤ 17)) ∧
    (q 23 = 18 → q 24 ≠ 18) :=
  seventeen_future24_exclusions q L hq hB hL hg hB0 hC0 hsmall h18 h19 h20 h21 h22

#print axioms seventeen_future24_exclusions

import P196.Direct196Nongrowth.Earlier000TenFourteenNineIncoming

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000TenFourteenNineIncoming

set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 14)
    (h2 : nextColumns q L 2 = 9) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    q 0 = 5 ∧ q 1 = 7 ∧ q 2 = 4 ∧
    carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
    carry q (L - 1) = 0 ∧ carry q (L - 2) = 0 ∧
    carry q (L - 3) = 1 :=
  ten_fourteen_nine_predecessor q L ha hL h0 h1 h2

#print axioms P196.Direct196Nongrowth.Earlier000TenFourteenNineIncoming.ten_fourteen_nine_predecessor

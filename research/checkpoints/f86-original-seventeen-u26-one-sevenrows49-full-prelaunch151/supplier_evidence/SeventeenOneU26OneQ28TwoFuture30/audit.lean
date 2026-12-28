import SeventeenOneU26OneQ28TwoFuture30
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneU26OneQ28TwoFuture30
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

example (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L)) (hL : 31 ≤ L)
    (hg : carry q L = 1) (hcB : carry (nextColumns q L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 → nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) i ≤ 9)
    (hq27 : q 27 = 16) (hq28 : q 28 = 2) (hq29 : q 29 = 7) (hq30 : q 30 = 0)
    (ql28 : carry q 28 = 1) (bl28 : carry (nextColumns q L) 28 = 0)
    (cl28 : carry (nextColumns (nextColumns q L) (L + 1)) 28 = 1) : False := future_sixteen_two_seven_zero_impossible q L hq hB hL hg hcB hcC hsmall hq27 hq28 hq29 hq30 ql28 bl28 cl28

example (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L)) (hL : 31 ≤ L)
    (hg : carry q L = 1) (hcB : carry (nextColumns q L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 → nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) i ≤ 9)
    (hq27 : q 27 = 16) (hq28 : q 28 = 2) (hq29 : q 29 = 9) (hq30 : q 30 = 9)
    (ql28 : carry q 28 = 1) (bl28 : carry (nextColumns q L) 28 = 0)
    (cl28 : carry (nextColumns (nextColumns q L) (L + 1)) 28 = 1) : False := future_sixteen_two_nine_nine_impossible q L hq hB hL hg hcB hcC hsmall hq27 hq28 hq29 hq30 ql28 bl28 cl28

#print axioms future_sixteen_two_seven_zero_impossible
#print axioms future_sixteen_two_nine_nine_impossible

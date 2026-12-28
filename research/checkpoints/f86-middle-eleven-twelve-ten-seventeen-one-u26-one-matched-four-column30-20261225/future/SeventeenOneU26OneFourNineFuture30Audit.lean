import SeventeenOneU26OneFourNineFuture30
namespace P196.Research.SeventeenOneU26OneFourNineFuture30Audit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneU26OneFourNineFuture30
set_option autoImplicit false
set_option Elab.async false
example (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L)) (hL : 31 ≤ L)
    (hg : carry q L = 1) (hcB : carry (nextColumns q L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 → nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hq27 : q 27 = 16) (hq28 : q 28 = 4) (hq29 : q 29 = 9)
    (ql28 : carry q 28 = 1) (bl28 : carry (nextColumns q L) 28 = 0)
    (cl28 : carry (nextColumns (nextColumns q L) (L + 1)) 28 = 1) :
    q 30 = 9 ∨ (14 ≤ q 30 ∧ q 30 ≤ 16) := by
  exact future_sixteen_four_nine_next q L hq hB hL hg hcB hcC hsmall hq27 hq28 hq29 ql28 bl28 cl28
#print axioms future_sixteen_four_nine_next
end P196.Research.SeventeenOneU26OneFourNineFuture30Audit

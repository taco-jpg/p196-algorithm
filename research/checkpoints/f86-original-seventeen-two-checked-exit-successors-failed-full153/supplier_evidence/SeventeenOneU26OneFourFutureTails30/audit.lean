import SeventeenOneU26OneFourFutureTails30
namespace P196.Research.FourFutureTails30Audit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneU26OneFourFutureTails30
set_option autoImplicit false
set_option Elab.async false
example (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L)) (hL : 31 ≤ L)
    (hg : carry q L = 1) (hcB : carry (nextColumns q L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 → nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hq27 : q 27 = 16) (hql28 : carry q 28 = 1)
    (hbl28 : carry (nextColumns q L) 28 = 0)
    (hcl28 : carry (nextColumns (nextColumns q L) (L + 1)) 28 = 1) :
    ¬((q 28=11 ∧ q 29=18 ∧ q 30=18) ∨ (q 28=9 ∧ q 29=2 ∧ q 30=9) ∨
      (q 28=18 ∧ q 29=16 ∧ q 30=18) ∨ (q 28=9 ∧ q 29=13 ∧ q 30=18)) := by
  exact future_four_bad_tails q L hq hB hL hg hcB hcC hsmall hq27 hql28 hbl28 hcl28
#print axioms future_four_bad_tails
end P196.Research.FourFutureTails30Audit

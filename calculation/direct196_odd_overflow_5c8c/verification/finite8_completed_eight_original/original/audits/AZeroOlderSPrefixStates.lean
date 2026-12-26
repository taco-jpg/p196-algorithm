import P196.Direct196Overflow.AZeroOlderSPrefixStates
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroOlderSPrefixStates
set_option autoImplicit false
set_option Elab.async false

example : ∀ (n : Nat) (q : Nat → Nat) (_ha : Admissible n q)
    (_hfit : 3≤n)
    (_h0 : nextColumns q n 0=9)
    (_h1 : nextColumns q n 1=9)
    (_h2 : nextColumns q n 2=11),
    carry q n=0 ∧ q 0=4 ∧ q 2=15 ∧
      actualState n q 1=nongrowing01 ∧
      ((q 1=9 ∧ actualState n q 2=nongrowing01 ∧
          actualState n q 3=nongrowing11) ∨
       (q 1=14 ∧ actualState n q 2=nongrowing11 ∧
          actualState n q 3=nongrowing10)) :=
  @Direct196Overflow.AZeroOlderSPrefixStates.prefix_nine_nine_eleven_complete_predecessor
#print axioms Direct196Overflow.AZeroOlderSPrefixStates.prefix_nine_nine_eleven_complete_predecessor

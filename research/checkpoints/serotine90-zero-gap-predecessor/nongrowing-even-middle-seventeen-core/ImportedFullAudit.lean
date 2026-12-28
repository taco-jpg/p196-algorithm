import P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen

open DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat→Nat) (N j : Nat)
    (hq : Admissible N q) (hWidth : N=2*j+2)
    (hZero : carry q N=0)
    (hTarget : nextColumns q N j=17) :
    (q j=8 ∧ carry q j=1 ∧ carry q (j+1)=0 ∧ carry q (j+2)=0) ∨
    (q j=18 ∧ carry q j=0 ∧ carry q (j+1)=1 ∧ carry q (j+2)=1) :=
  nongrowing_even_middle_seventeen q N j hq hWidth hZero hTarget

#print axioms P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen.nongrowing_even_middle_seventeen

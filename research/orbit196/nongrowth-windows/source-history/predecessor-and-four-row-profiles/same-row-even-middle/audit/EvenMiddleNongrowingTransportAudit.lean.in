import P196.Direct196Nongrowth.EvenMiddleNongrowingTransport

open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.EvenMiddleNongrowingTransport
set_option autoImplicit false
set_option Elab.async false

example (q r : Nat → Nat) (R j : Nat)
    (hq : Admissible R q) (hj : 2 ≤ j)
    (hWidth : R=2*j-2) (hZero : carry q R=0)
    (hMap : ∀ i, i<R → nextColumns q R i=r i) :
    carry q j=carry q (j-1) ∧
      r (j-2)+19*carry q (j-1)=2*q (j-2)+carry q (j-2) :=
  same_even_middle_nongrowing_transfer q r R j hq hj hWidth hZero hMap

#print axioms P196.Direct196Nongrowth.EvenMiddleNongrowingTransport.same_even_middle_nongrowing_transfer

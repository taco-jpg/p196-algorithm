import P196.Direct196Nongrowth.KFourOuterStepImage

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnKernel.PalindromeBridge

set_option autoImplicit false
set_option Elab.async false

example
    (n N L W : Nat) (d e : Nat → Nat)
    (hs : Canonical n d L) (ht : Canonical N e W)
    (hstep : step n=N) (hng : carry (columnSum d L) L=0) :
    e (W-1)=e 0 ∨ e (W-1)=e 0+1 := by
  exact @Direct196Nongrowth.KFourOuterStepImage.nongrowing_outer_digits n N L W d e hs ht hstep hng

#print axioms Direct196Nongrowth.KFourOuterStepImage.nongrowing_outer_digits

example
    (N W : Nat) (e : Nat → Nat) (ht : Canonical N e W)
    (hlead : 1<e (W-1))
    (hpair : e (W-1)≠e 0 ∧ e (W-1)≠e 0+1) :
    ∀ n, step n≠N := by
  exact @Direct196Nongrowth.KFourOuterStepImage.leading_units_image_obstruction N W e ht hlead hpair

#print axioms Direct196Nongrowth.KFourOuterStepImage.leading_units_image_obstruction


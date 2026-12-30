import P196.Actual196C2BOneJZeroFirstGrowingNinePort

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingNinePortScalar
open Actual196C2BOneJZeroFirstGrowingNinePort

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (_h : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (_hv : v=0) (_hiSix : I 6=16) (_hiSeven : I 7=9),
  DecimalDigits.carry G (L-7)=1 :=
  Actual196C2BOneJZeroFirstGrowingNinePort.first_growing_sixteen_nine_reverse_seven_one

#check Actual196C2BOneJZeroFirstGrowingNinePort.first_growing_sixteen_nine_reverse_seven_one
#print axioms Actual196C2BOneJZeroFirstGrowingNinePort.first_growing_sixteen_nine_reverse_seven_one


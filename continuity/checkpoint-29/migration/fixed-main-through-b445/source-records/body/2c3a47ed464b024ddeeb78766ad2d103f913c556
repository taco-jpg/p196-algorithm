import P196.Actual196C2BOneJZeroFirstGrowingPositivePorts

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthCoupling Actual196C2BOneJZeroFirstGrowingPositivePorts

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (_h : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (_hv : v=0) (_hiSix : I 6=16) (_hiSeven : I 7=9),
  FirstGrowingPositivePortFrame L N M V v I H G F E A P C :=
  Actual196C2BOneJZeroFirstGrowingPositivePorts.first_growing_sixteen_nine_positive_ports

#check Actual196C2BOneJZeroFirstGrowingPositivePorts.first_growing_sixteen_nine_positive_ports
#print axioms Actual196C2BOneJZeroFirstGrowingPositivePorts.first_growing_sixteen_nine_positive_ports

example : ∀ (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (_h : FirstGrowingPositivePortFrame L N M V v I H G F E A P C),
  FirstGrowingEighthFrame L N M V v I H G F E A P C :=
  Actual196C2BOneJZeroFirstGrowingPositivePorts.first_growing_positive_ports_preserve_frame

#check Actual196C2BOneJZeroFirstGrowingPositivePorts.first_growing_positive_ports_preserve_frame
#print axioms Actual196C2BOneJZeroFirstGrowingPositivePorts.first_growing_positive_ports_preserve_frame

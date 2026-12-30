import P196.Orbit196.NongrowthWindows.Incoming.ThreeStepExteriorCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourThreeIncomingCore

set_option autoImplicit false
set_option Elab.async false

example (Y W : Nat) (y : Nat → Nat) (hy : Canonical Y y W)
    (hW : 3≤W) (hunit : y 0=0) (hlead : y (W-1)=1)
    (hsecond : y 1+y (W-2)=6)
    (hthird : y 2+y (W-3)≤3) (Z : Nat) : step Z≠Y := by
  exact @Direct196Nongrowth.KFourThreeIncomingCore.zero_six_small_third_not_in_image
    Y W y hy hW hunit hlead hsecond hthird Z

#print axioms Direct196Nongrowth.KFourThreeIncomingCore.zero_six_small_third_not_in_image

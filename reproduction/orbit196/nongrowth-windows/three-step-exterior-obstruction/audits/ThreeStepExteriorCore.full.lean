import P196.Orbit196.NongrowthWindows.Incoming.ThreeStepExteriorCore

open Lychrel196 DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

example
    (Y W : Nat) (y : Nat → Nat) (hy : Canonical Y y W)
    (hW : 3≤W) (hunit : y 0=0) (hlead : y (W-1)=1)
    (hsecond : y 1+y (W-2)=6)
    (hthird : y 2+y (W-3)≤3) : ∀ Z, step Z≠Y := by
  exact @Direct196Nongrowth.KFourThreeIncomingCore.zero_six_small_third_not_in_image Y W y hy hW hunit hlead hsecond hthird

example
    (B W X Y Z : Nat) (b : Nat → Nat) (hB : Canonical B b W)
    (h0 : b 0=2) (hN : b (W-1)=3)
    (h1 : b 1=2) (hR1 : b (W-2)=2)
    (h2 : b 2=5) (hR2 : b (W-3)=4)
    (hX : step X=B) (hY : step Y=X) (hZ : step Z=Y) : False := by
  exact @Direct196Nongrowth.KFourThreeIncomingCore.three_incoming_obstruction B W X Y Z b hB h0 hN h1 hR1 h2 hR2 hX hY hZ

example
    (B W Z : Nat) (b : Nat → Nat) (hB : Canonical B b W)
    (h0 : b 0=2) (hN : b (W-1)=3)
    (h1 : b 1=2) (hR1 : b (W-2)=2)
    (h2 : b 2=5) (hR2 : b (W-3)=4) :
    step (step (step Z))≠B := by
  exact @Direct196Nongrowth.KFourThreeIncomingCore.three_step_image_obstruction B W Z b hB h0 hN h1 hR1 h2 hR2

#print axioms Direct196Nongrowth.KFourThreeIncomingCore.zero_six_small_third_not_in_image
#print axioms Direct196Nongrowth.KFourThreeIncomingCore.three_incoming_obstruction
#print axioms Direct196Nongrowth.KFourThreeIncomingCore.three_step_image_obstruction

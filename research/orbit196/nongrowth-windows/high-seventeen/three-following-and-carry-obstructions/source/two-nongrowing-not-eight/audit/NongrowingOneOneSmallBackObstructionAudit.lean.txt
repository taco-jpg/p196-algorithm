import P196.Direct196Nongrowth.NongrowingOneOneSmallBackObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap

open Direct196Nongrowth.NongrowingOneOneSmallBackObstruction

example
    (d u r : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u) (hr : Admissible L r)
    (hi : i<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hDU : nextColumns d L i=u i) (hUR : nextColumns u L i=r i)
    (hDLow : carry d i=1) (hULow : carry u i=1)
    (hDBack : backCarry d L i=0)
    (hBackSum : backCarry u L i+backCarry r L i≤1) :
    d i≠8 := by
  exact one_one_zero_back_ne_eight d u r L i hd hu hr hi hDNG hUNG hDU hUR hDLow hULow hDBack hBackSum

#print axioms Direct196Nongrowth.NongrowingOneOneSmallBackObstruction.one_one_zero_back_ne_eight

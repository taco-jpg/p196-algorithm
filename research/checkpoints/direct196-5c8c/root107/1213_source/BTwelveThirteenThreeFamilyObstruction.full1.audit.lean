import P196.Direct196Overflow.BTwelveThirteenThreeFamilyObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (t n j : Nat) (d : Nat → Nat) (jbit : j<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,13,3+9*j]) : False :=
  BTwelveThirteenThreeFamilyObstruction.actual_twelve_thirteen_three_family_impossible
    t n j d jbit can head

#print axioms Direct196Overflow.BTwelveThirteenThreeFamilyObstruction.actual_twelve_thirteen_three_family_impossible

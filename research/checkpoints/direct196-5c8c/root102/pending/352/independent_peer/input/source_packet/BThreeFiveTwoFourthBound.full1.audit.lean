import P196.Direct196Overflow.BThreeFiveTwoFourthBound

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
set_option autoImplicit false
set_option Elab.async false

example : ∀ (t n B : Nat) (d : Nat → Nat) (_room : 5≤n)
    (_can : Canonical (orbit 196 t) d n)
    (_head : wordPrefix (columnSum d n) 4=[3,5,2,B]), B≤10 :=
  Direct196Overflow.BThreeFiveTwoFourthBound.actual_three_five_two_fourth_le_ten

#print axioms Direct196Overflow.BThreeFiveTwoFourthBound.actual_three_five_two_fourth_le_ten

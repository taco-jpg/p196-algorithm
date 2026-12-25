import P196.Direct196Nongrowth.ActualTenNineEighthBridge

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : (carry (columnSum d L) L = 0 ∧
  carry (nextColumns (columnSum d L) L) L = 0 ∧
  carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L)
    (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L + 1)) (L + 1))
    (L + 1) = 0))
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,10,9,9]) :
    columnSum d L 6 ∈ [0,1,4,8,9] :=
  P196.Direct196Nongrowth.ActualTenNineEighthBridge.actual196_0001000_ten_nine_seventh t d L hd hL hclock hpal hcurrent

#print axioms P196.Direct196Nongrowth.ActualTenNineEighthBridge.actual196_0001000_ten_nine_seventh

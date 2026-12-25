import P196.Direct196Nongrowth.ActualTenEightWidthSeventeen

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,10,9,8])
    (hthree : columnSum d L 6 = 3) : 17 ≤ L :=
  P196.Direct196Nongrowth.ActualTenEightWidthSeventeen.actual196_ten_eight_seventh_three_width t d L hd hL hcurrent hthree

#print axioms P196.Direct196Nongrowth.ActualTenEightWidthSeventeen.actual196_ten_eight_seventh_three_width

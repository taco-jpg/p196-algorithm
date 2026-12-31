import P196.Direct196Nongrowth.KFourSixNineFourActualCore

open Lychrel196 DecimalDigits

example
    (n K : Nat) (v : Nat → Nat)
    (hv : Canonical (orbit 196 n) v K) (hK : 7 ≤ K)
    (h0 : columnSum v K 0 = 6)
    (h1 : columnSum v K 1 = 9)
    (h2 : columnSum v K 2 = 4) :
    columnSum v K 3 ≤ 11 := by
  exact Direct196Nongrowth.KFourSixNineFourActualCore.actual_six_nine_four_fourth_le_eleven n K v hv hK h0 h1 h2

#print axioms Direct196Nongrowth.KFourSixNineFourActualCore.actual_six_nine_four_fourth_le_eleven

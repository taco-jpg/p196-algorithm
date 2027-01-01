import P196.Actual196TenZeroZeroNineIncomingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenZeroZeroNineIncomingHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196TenZeroZeroNineIncomingHistory.actual_five_zero_zero_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,0,0]) : False := by
  exact @Actual196TenZeroZeroNineIncomingHistory.actual_five_zero_zero_impossible t L d hL hd hp
#print axioms Actual196TenZeroZeroNineIncomingHistory.actual_five_zero_zero_impossible

#check @Actual196TenZeroZeroNineIncomingHistory.actual_ten_zero_zero_nine_history
example
    (t L D : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hD : D=4 ∨ D=14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[10,0,0,9,D]) :
    TenZeroZeroNineActualHistory t L D d := by
  exact @Actual196TenZeroZeroNineIncomingHistory.actual_ten_zero_zero_nine_history t L D d hL hD hd hp
#print axioms Actual196TenZeroZeroNineIncomingHistory.actual_ten_zero_zero_nine_history

#check @Actual196TenZeroZeroNineIncomingHistory.actual_five_zero_zero_impossible
#check @Actual196TenZeroZeroNineIncomingHistory.actual_ten_zero_zero_nine_history

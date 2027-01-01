import P196.Actual196HeadEighteenZeroZeroTenEarlierHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenZeroZeroTenEarlierHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HeadEighteenZeroZeroTenEarlierHistory.actual_head_eighteen_ten_earlier_history
example
    (t L : Nat) (r : Nat → Nat) (hL : 6≤L)
    (hr : Canonical (orbit 196 t) r L)
    (hp : wordPrefix (columnSum r L) 6=[18,3,7,5,10,10]) :
    HeadEighteenTenEarlierHistory t L r :=
  Actual196HeadEighteenZeroZeroTenEarlierHistory.actual_head_eighteen_ten_earlier_history
    t L r hL hr hp
#print axioms Actual196HeadEighteenZeroZeroTenEarlierHistory.actual_head_eighteen_ten_earlier_history

#check @Actual196HeadEighteenZeroZeroTenEarlierHistory.refine_actual_head_eighteen_zero_zero_ten_history
example
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenEarlierHistory t R r) :=
  Actual196HeadEighteenZeroZeroTenEarlierHistory.refine_actual_head_eighteen_zero_zero_ten_history
    t R K c d x y z v w n r q hr old
#print axioms Actual196HeadEighteenZeroZeroTenEarlierHistory.refine_actual_head_eighteen_zero_zero_ten_history

#check @Actual196HeadEighteenZeroZeroTenEarlierHistory.actual_head_eighteen_ten_earlier_history
#check @Actual196HeadEighteenZeroZeroTenEarlierHistory.refine_actual_head_eighteen_zero_zero_ten_history

import P196.Actual196FiveSeventeenNineEightGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FiveSeventeenNineEightEarlier
open Actual196FiveSeventeenNineEightGrowingHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (d : Nat → Nat)
    (old : FiveSeventeenNineEightEarlierHistory t L d) :
    FiveSeventeenNineEightGrowingHistory t L d :=
  Actual196FiveSeventeenNineEightGrowingHistory.refine_five_seventeen_nine_eight_growing t L d old

example
    (t L : Nat) (d : Nat → Nat)
    (history : FiveSeventeenNineEightGrowingHistory t L d) :
    FiveSeventeenNineEightEarlierHistory t L d :=
  Actual196FiveSeventeenNineEightGrowingHistory.five_seventeen_nine_eight_growing_preserves t L d history

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[5,17,14,11,9,8]) :
    FiveSeventeenNineEightGrowingHistory t L d :=
  Actual196FiveSeventeenNineEightGrowingHistory.actual_five_seventeen_nine_eight_growing t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat)
    (old : ElevenFifteenTenEarlierHistory t L d) :
    ElevenFifteenTenGrowingHistory t L d :=
  Actual196FiveSeventeenNineEightGrowingHistory.refine_eleven_fifteen_ten_growing t L d old

example
    (t L : Nat) (d : Nat → Nat)
    (history : ElevenFifteenTenGrowingHistory t L d) :
    ElevenFifteenTenEarlierHistory t L d :=
  Actual196FiveSeventeenNineEightGrowingHistory.eleven_fifteen_ten_growing_preserves t L d history

example
    (t L a b : Nat) (d : Nat → Nat)
    (hL : 7≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[11,6+9*a,1+9*b,3,9,18]) :
    a=1 ∧ b=1 ∧ ElevenFifteenTenGrowingHistory t L d :=
  Actual196FiveSeventeenNineEightGrowingHistory.actual_eleven_six_one_high_sixth_growing t L a b d hL ha hb hd hp

#check Actual196FiveSeventeenNineEightGrowingHistory.refine_five_seventeen_nine_eight_growing
#print axioms Actual196FiveSeventeenNineEightGrowingHistory.refine_five_seventeen_nine_eight_growing
#check Actual196FiveSeventeenNineEightGrowingHistory.five_seventeen_nine_eight_growing_preserves
#print axioms Actual196FiveSeventeenNineEightGrowingHistory.five_seventeen_nine_eight_growing_preserves
#check Actual196FiveSeventeenNineEightGrowingHistory.actual_five_seventeen_nine_eight_growing
#print axioms Actual196FiveSeventeenNineEightGrowingHistory.actual_five_seventeen_nine_eight_growing
#check Actual196FiveSeventeenNineEightGrowingHistory.refine_eleven_fifteen_ten_growing
#print axioms Actual196FiveSeventeenNineEightGrowingHistory.refine_eleven_fifteen_ten_growing
#check Actual196FiveSeventeenNineEightGrowingHistory.eleven_fifteen_ten_growing_preserves
#print axioms Actual196FiveSeventeenNineEightGrowingHistory.eleven_fifteen_ten_growing_preserves
#check Actual196FiveSeventeenNineEightGrowingHistory.actual_eleven_six_one_high_sixth_growing
#print axioms Actual196FiveSeventeenNineEightGrowingHistory.actual_eleven_six_one_high_sixth_growing

#check @Actual196FiveSeventeenNineEightGrowingHistory.refine_five_seventeen_nine_eight_growing
#check @Actual196FiveSeventeenNineEightGrowingHistory.five_seventeen_nine_eight_growing_preserves
#check @Actual196FiveSeventeenNineEightGrowingHistory.actual_five_seventeen_nine_eight_growing
#check @Actual196FiveSeventeenNineEightGrowingHistory.refine_eleven_fifteen_ten_growing
#check @Actual196FiveSeventeenNineEightGrowingHistory.eleven_fifteen_ten_growing_preserves
#check @Actual196FiveSeventeenNineEightGrowingHistory.actual_eleven_six_one_high_sixth_growing

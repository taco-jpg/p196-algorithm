import P196.Actual196FifteenNineTwelveIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196FifteenNineTwelveIncoming
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenNineTwelveIncoming.actual_three_nine_eighteen_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[3,9,18]) : False :=
  Actual196FifteenNineTwelveIncoming.actual_three_nine_eighteen_impossible t L d hL hd hp
#print axioms Actual196FifteenNineTwelveIncoming.actual_three_nine_eighteen_impossible

#check @Actual196FifteenNineTwelveIncoming.actual_seven_nine_sixteen_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[7,9,16]) : False :=
  Actual196FifteenNineTwelveIncoming.actual_seven_nine_sixteen_impossible t L d hL hd hp
#print axioms Actual196FifteenNineTwelveIncoming.actual_seven_nine_sixteen_impossible

#check @Actual196FifteenNineTwelveIncoming.actual_fifteen_nine_twelve_nongrowing_predecessor
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[15,9,12]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 3=[7,14,15] ∧ t-1<t :=
  Actual196FifteenNineTwelveIncoming.actual_fifteen_nine_twelve_nongrowing_predecessor t L d hL hd hp
#print axioms Actual196FifteenNineTwelveIncoming.actual_fifteen_nine_twelve_nongrowing_predecessor

#check @Actual196FifteenNineTwelveIncoming.actual_seven_fourteen_fifteen_growing_predecessor
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[7,14,15]) :
    ∃ e K a b, Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 4≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ a<2 ∧ b<2 ∧
      wordPrefix (columnSum e K) 3=[16,7+9*a,8+9*b] ∧ t-1<t :=
  Actual196FifteenNineTwelveIncoming.actual_seven_fourteen_fifteen_growing_predecessor t L d hL hd hp
#print axioms Actual196FifteenNineTwelveIncoming.actual_seven_fourteen_fifteen_growing_predecessor

#check @Actual196FifteenNineTwelveIncoming.actual_fifteen_nine_twelve_two_step_history
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[15,9,12]) :
    FifteenNineTwelveActualHistory t L d :=
  Actual196FifteenNineTwelveIncoming.actual_fifteen_nine_twelve_two_step_history t L d hL hd hp
#print axioms Actual196FifteenNineTwelveIncoming.actual_fifteen_nine_twelve_two_step_history


#check @Actual196FifteenNineTwelveIncoming.actual_three_nine_eighteen_impossible
#check @Actual196FifteenNineTwelveIncoming.actual_seven_nine_sixteen_impossible
#check @Actual196FifteenNineTwelveIncoming.actual_fifteen_nine_twelve_nongrowing_predecessor
#check @Actual196FifteenNineTwelveIncoming.actual_seven_fourteen_fifteen_growing_predecessor
#check @Actual196FifteenNineTwelveIncoming.actual_fifteen_nine_twelve_two_step_history

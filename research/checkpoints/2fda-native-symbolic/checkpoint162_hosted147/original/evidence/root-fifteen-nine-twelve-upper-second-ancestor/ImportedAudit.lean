import P196.Actual196FifteenNineTwelveUpperSecondAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open Actual196FifteenNineTwelveIncoming
open Actual196FifteenNineTwelveOrderedAncestorBits
open Actual196FifteenNineTwelveUpperSecondAncestor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : V≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,0,9,V]) : False :=
  actual_one_zero_nine_small_fourth_impossible t L V d hL hV hd hp

example
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : V≤14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,0,18,V]) : False :=
  actual_two_zero_eighteen_small_fourth_impossible t L V d hL hV hd hp

example
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : V≤9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,1,17,V]) : False :=
  actual_four_one_seventeen_small_fourth_impossible t L V d hL hV hd hp

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[8,3,14]) : False :=
  actual_eight_three_fourteen_impossible t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[16,7,8]) : False :=
  actual_sixteen_seven_eight_impossible t L d hL hd hp

example
    (t L a b : Nat) (d : Nat → Nat) (hL : 4≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[16,7+9*a,8+9*b]) : a=1 :=
  actual_sixteen_seven_eight_upper_second_bit t L a b d hL ha hb hd hp

example
    (t L : Nat) (d : Nat → Nat) (h : OrderedAncestorBitsHistory t L d) :
    UpperSecondAncestorHistory t L d :=
  refine_upper_second_ancestor t L d h

#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.actual_one_zero_nine_small_fourth_impossible
#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.actual_two_zero_eighteen_small_fourth_impossible
#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.actual_four_one_seventeen_small_fourth_impossible
#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.actual_eight_three_fourteen_impossible
#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.actual_sixteen_seven_eight_impossible
#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.actual_sixteen_seven_eight_upper_second_bit
#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.refine_upper_second_ancestor

#check @Actual196FifteenNineTwelveUpperSecondAncestor.actual_one_zero_nine_small_fourth_impossible
#check @Actual196FifteenNineTwelveUpperSecondAncestor.actual_two_zero_eighteen_small_fourth_impossible
#check @Actual196FifteenNineTwelveUpperSecondAncestor.actual_four_one_seventeen_small_fourth_impossible
#check @Actual196FifteenNineTwelveUpperSecondAncestor.actual_eight_three_fourteen_impossible
#check @Actual196FifteenNineTwelveUpperSecondAncestor.actual_sixteen_seven_eight_impossible
#check @Actual196FifteenNineTwelveUpperSecondAncestor.actual_sixteen_seven_eight_upper_second_bit
#check @Actual196FifteenNineTwelveUpperSecondAncestor.refine_upper_second_ancestor

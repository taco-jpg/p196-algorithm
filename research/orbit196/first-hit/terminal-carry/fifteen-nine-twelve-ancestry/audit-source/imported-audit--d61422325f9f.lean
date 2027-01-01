import P196.Actual196FifteenNineTwelveOrderedAncestorBits

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open Actual196FifteenNineTwelveIncoming
open Actual196FifteenNineTwelveOrderedAncestorBits

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[8,3,18]) : False :=
  actual_eight_three_eighteen_impossible t L d hL hd hp

example (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[16,7,17]) : False :=
  actual_sixteen_seven_seventeen_impossible t L d hL hd hp

example (t L a b : Nat) (d : Nat → Nat) (hL : 4≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[16,7+9*a,8+9*b]) : b≤a :=
  actual_sixteen_seven_eight_ordered_bits t L a b d hL ha hb hd hp

example (t L : Nat) (d : Nat → Nat) (h : FifteenNineTwelveActualHistory t L d) :
    OrderedAncestorBitsHistory t L d :=
  refine_ordered_ancestor_bits t L d h

#print axioms Actual196FifteenNineTwelveOrderedAncestorBits.actual_eight_three_eighteen_impossible
#print axioms Actual196FifteenNineTwelveOrderedAncestorBits.actual_sixteen_seven_seventeen_impossible
#print axioms Actual196FifteenNineTwelveOrderedAncestorBits.actual_sixteen_seven_eight_ordered_bits
#print axioms Actual196FifteenNineTwelveOrderedAncestorBits.refine_ordered_ancestor_bits

#check @Actual196FifteenNineTwelveOrderedAncestorBits.actual_eight_three_eighteen_impossible
#check @Actual196FifteenNineTwelveOrderedAncestorBits.actual_sixteen_seven_seventeen_impossible
#check @Actual196FifteenNineTwelveOrderedAncestorBits.actual_sixteen_seven_eight_ordered_bits
#check @Actual196FifteenNineTwelveOrderedAncestorBits.refine_ordered_ancestor_bits

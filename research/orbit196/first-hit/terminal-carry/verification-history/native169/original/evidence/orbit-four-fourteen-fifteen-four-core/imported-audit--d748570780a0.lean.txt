import P196.Actual196FourFourteenFifteenFourObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,14,15,4]) : False := by
  exact Actual196FourFourteenFifteenFourObstruction.actual_four_fourteen_fifteen_four_impossible
    t L d hL hd hp

#check Actual196FourFourteenFifteenFourObstruction.actual_four_fourteen_fifteen_four_impossible
#print axioms Actual196FourFourteenFifteenFourObstruction.actual_four_fourteen_fifteen_four_impossible

#check @Actual196FourFourteenFifteenFourObstruction.actual_four_fourteen_fifteen_four_impossible

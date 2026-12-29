import P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalPrefixObstruction P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth

set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hp : Prefix (iterPairs q L 3).2 (iterPairs q L 3).1 5 7 4) :
    carry (iterPairs q L 2).2 (iterPairs q L 2).1 = 1 :=
  three_step_five_seven_four_last_carry_one q L ha hp

example
    (n W Z : Nat) (p d : Nat → Nat) (hn : 0 < n)
    (hp : Canonical (orbit n 2) p W)
    (hd : Canonical (orbit n 3) d Z)
    (hPrefix : Prefix (columnSum d Z) Z 5 7 4) :
    carry (columnSum p W) W = 1 :=
  numeric_three_step_five_seven_four_incoming_grows n W Z p d hn hp hd hPrefix

example
    (T W Z : Nat) (p d : Nat → Nat)
    (hp : Canonical (orbit 196 (T - 1)) p W)
    (hd : Canonical (orbit 196 T) d Z)
    (hPrefix : Prefix (columnSum d Z) Z 5 7 4) :
    carry (columnSum p W) W = 1 ∧ 4 ≤ W ∧ Z = W + 1 ∧
    (∀ i, i < Z → nextColumns (columnSum p W) W i = columnSum d Z i) ∧
    3 ≤ T ∧ FiveSevenFourGrowingIncoming (columnSum p W) W :=
  actual196_five_seven_four_incoming_grows T W Z p d hp hd hPrefix

#print axioms three_step_five_seven_four_last_carry_one
#print axioms numeric_three_step_five_seven_four_incoming_grows
#print axioms actual196_five_seven_four_incoming_grows

import P196.Direct196Overflow.BFourNineFifteenFiveElevenNongrowingImpossible

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example
    (t L : Nat) (d : Nat → Nat) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[1,2,8,16,2]) : False :=
  _root_.Direct196Overflow.BFourNineFifteenFiveElevenNongrowingImpossible.actual_one_two_eight_sixteen_two_impossible t L d room can head

example
    (t L : Nat) (d : Nat → Nat) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[2,4,17,12,5]) : False :=
  _root_.Direct196Overflow.BFourNineFifteenFiveElevenNongrowingImpossible.actual_two_four_seventeen_twelve_five_impossible t L d room can head

example
    (t L : Nat) (d : Nat → Nat) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (zero : carry (columnSum d L) L=0)
    (head : wordPrefix (nextColumns (columnSum d L) L) 5=[4,9,15,5,11]) :
    False :=
  _root_.Direct196Overflow.BFourNineFifteenFiveElevenNongrowingImpossible.actual_nongrowing_to_four_nine_fifteen_five_eleven_impossible t L d room can zero head

#print axioms Direct196Overflow.BFourNineFifteenFiveElevenNongrowingImpossible.actual_one_two_eight_sixteen_two_impossible
#print axioms Direct196Overflow.BFourNineFifteenFiveElevenNongrowingImpossible.actual_two_four_seventeen_twelve_five_impossible
#print axioms Direct196Overflow.BFourNineFifteenFiveElevenNongrowingImpossible.actual_nongrowing_to_four_nine_fifteen_five_eleven_impossible

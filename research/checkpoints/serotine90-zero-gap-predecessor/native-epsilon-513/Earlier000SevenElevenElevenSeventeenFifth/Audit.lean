import P196.Direct196Nongrowth.Earlier000SevenElevenElevenSeventeenFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (OverflowTail)
open P196.Direct196Nongrowth.Earlier000SevenElevenElevenSeventeenFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example : OverflowTail [11,11,17] [13,7,9] 16 1 1 := by
  exact seventeen_fourth_local_witness

example (v : Nat) (s : List Nat)
    (h : OverflowTail [11,11,17,v] s 16 1 1) : v ≤ 9 := by
  exact seven_eleven_eleven_seventeen_fifth_upper v s h

example (t L v : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [7,11,11,17,v]) : v ≤ 9 := by
  exact actual_seven_eleven_eleven_seventeen_fifth_upper t L v d hL hd hp

#print axioms P196.Direct196Nongrowth.Earlier000SevenElevenElevenSeventeenFifth.seventeen_fourth_local_witness
#print axioms P196.Direct196Nongrowth.Earlier000SevenElevenElevenSeventeenFifth.seven_eleven_eleven_seventeen_fifth_upper
#print axioms P196.Direct196Nongrowth.Earlier000SevenElevenElevenSeventeenFifth.actual_seven_eleven_eleven_seventeen_fifth_upper

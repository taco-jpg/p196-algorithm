import P196.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateExcluded
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example (t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 102≤t)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[4,14,14,15,11]) : False :=
  _root_.Direct196Overflow.BFourFourteenFourteenFifteenElevenLateExcluded.actual_four_fourteen_fourteen_fifteen_eleven_late_impossible
    t L d room late can head

#print axioms Direct196Overflow.BFourFourteenFourteenFifteenElevenLateExcluded.actual_four_fourteen_fourteen_fifteen_eleven_late_impossible

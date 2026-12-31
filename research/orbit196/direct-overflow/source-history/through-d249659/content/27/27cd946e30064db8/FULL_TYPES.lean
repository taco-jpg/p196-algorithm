import P196.Direct196Overflow.BFourteenEighteenOneThirteenUpperCuts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization

example (t n v : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 5=[14,18,1,13,v]) : v=0 :=
  Direct196Overflow.BFourteenEighteenOneThirteenUpperCuts.actual_fourteen_eighteen_one_thirteen_fifth_zero t n v d room can head

#print axioms Direct196Overflow.BFourteenEighteenOneThirteenUpperCuts.actual_fourteen_eighteen_one_thirteen_fifth_zero

example (t n k v : Nat) (d : Nat → Nat) (room : 6≤n) (kbit : k<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[14,18,1,4+9*k,0,v]) : v≤8 :=
  Direct196Overflow.BFourteenEighteenOneThirteenUpperCuts.actual_fourteen_eighteen_one_zero_fifth_sixth_bound t n k v d room kbit can head

#print axioms Direct196Overflow.BFourteenEighteenOneThirteenUpperCuts.actual_fourteen_eighteen_one_zero_fifth_sixth_bound

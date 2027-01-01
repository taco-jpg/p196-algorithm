import P196.Actual196NongrowthAdjacency.TenThreeTwelveNineTerminalSelection
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.TenThreeTwelveNineTerminalSelection
set_option autoImplicit false
set_option Elab.async false

example
    (t W b u v : Nat) (d : Nat → Nat) (room : 6≤W)
    (bBit : b≤1) (uBit : u≤1) (vBit : v≤1)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=
      [10,3+9*b,12,9,3,9-2*u+9*v]) : b=0 :=
  actual_terminal_second_bit_zero t W b u v d room bBit uBit vBit can word

#print axioms actual_terminal_second_bit_zero

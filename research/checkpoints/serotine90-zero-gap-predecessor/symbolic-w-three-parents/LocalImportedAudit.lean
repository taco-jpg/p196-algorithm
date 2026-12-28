import P196.Direct196Nongrowth.TenPrefixLocalObstructions

open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.TenPrefixLocalObstructions
set_option autoImplicit false

example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 4 ≤ N)
    (h0 : nextColumns q N 0 = 10) (h1 : nextColumns q N 1 = 15)
    (h2 : nextColumns q N 2 = 14) (h3 : nextColumns q N 3 = 0) : False :=
  no_output_ten_fifteen_fourteen_zero q N hq hN h0 h1 h2 h3

example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (h0 : nextColumns q N 0 = 10) (h1 : nextColumns q N 1 = 6)
    (h2 : nextColumns q N 2 = 5) (h3 : nextColumns q N 3 = 0)
    (h4 : nextColumns q N 4 = 0) : False :=
  no_output_ten_six_five_zero_zero q N hq hN h0 h1 h2 h3 h4

#print axioms P196.Direct196Nongrowth.TenPrefixLocalObstructions.no_output_ten_fifteen_fourteen_zero
#print axioms P196.Direct196Nongrowth.TenPrefixLocalObstructions.no_output_ten_six_five_zero_zero

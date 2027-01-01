import P196.Actual196NongrowthAdjacency.FourteenTwoFiveSixExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open P196.Actual196NongrowthAdjacency.FourteenTwoFiveSixExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (t W a b c u v : Nat) (d : Nat → Nat) (room : 6≤W)
    (abit : a≤1) (bbit : b≤1) (cbit : c≤1) (ubit : u≤1) (vbit : v≤1)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=
      [14,2+9*a,5+9*b,4+9*c,7+9*u,2+9*v]) : False :=
  actual_fourteen_two_five_six_impossible t W a b c u v d room abit bbit cbit ubit vbit can word

#print axioms actual_fourteen_two_five_six_impossible

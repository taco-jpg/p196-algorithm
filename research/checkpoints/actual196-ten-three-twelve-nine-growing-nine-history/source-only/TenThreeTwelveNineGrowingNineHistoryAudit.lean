import P196.Actual196NongrowthAdjacency.TenThreeTwelveNineGrowingNineHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Actual196NongrowthAdjacency.TenThreeTwelveNineThreeGrowingHistory
open P196.Actual196NongrowthAdjacency.TenThreeTwelveNineGrowingNineHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) (J : Nat)
    (history : GrowingGrowingHistory t W 9 d e K f J) :
    GrowingGrowingNineHistory t W d e K f J :=
  refine_same_growing_growing_nine t W d e K f J history

#print axioms refine_same_growing_growing_nine

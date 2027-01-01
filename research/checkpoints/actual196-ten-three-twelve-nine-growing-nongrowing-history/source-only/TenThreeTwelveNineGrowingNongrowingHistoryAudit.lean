import P196.Actual196NongrowthAdjacency.TenThreeTwelveNineGrowingNongrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.TenThreeTwelveNineThreeGrowingHistory
open P196.Actual196NongrowthAdjacency.TenThreeTwelveNineGrowingNongrowingHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t W u : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) (J : Nat)
    (ubit : u<2)
    (history : GrowingIncomingHistory t W (9-2*u) d e K)
    (previous : PreviousColumnRow (t-1) K e f J 0) :
    GrowingNongrowingTerminalHistory t W u d e K f J :=
  refine_same_growing_nongrowing_terminal t W u d e K f J ubit history previous

#print axioms refine_same_growing_nongrowing_terminal

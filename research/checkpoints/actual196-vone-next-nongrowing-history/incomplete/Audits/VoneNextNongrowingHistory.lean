import P196.Actual196NongrowthAdjacency.VoneNextNongrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit
open P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory
open P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory
set_option autoImplicit false
set_option Elab.async false
open P196.Actual196NongrowthAdjacency.VoneNextNongrowingHistory

example
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat)
    (aBit : a<2) (bBit : b<2) (cBit : c<2)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (order : u≤w)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z])
    (previous : PreviousColumnRow t L d e K 0) :
    CompleteNongrowingHistory t L a b c w u z d e K := by
  exact P196.Actual196NongrowthAdjacency.VoneNextNongrowingHistory.refine_supplied_vone_next_nongrowing_history t L a b c w u z d e K aBit bBit cBit wBit uBit zBit order room can word previous
#print axioms P196.Actual196NongrowthAdjacency.VoneNextNongrowingHistory.refine_supplied_vone_next_nongrowing_history

example
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat) :
  P196.Actual196NongrowthAdjacency.VoneNextNongrowingHistory.CompleteNongrowingHistory t L a b c w u z d e K ↔
    (PreviousColumnRow t L d e K 0 ∧
  Canonical (orbit 196 t) d L ∧ 6≤L ∧
  a<2 ∧ b<2 ∧ c<2 ∧ w<2 ∧ u<2 ∧ z<2 ∧ u≤w ∧
  wordPrefix (columnSum d L) 5=
    [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z] ∧
  a=1 ∧ b=1 ∧
  ∃ f J, SelectedGrowingHistory (t-1) K b 1 e f J ∧
    NongrowingGrowingHistory t L w c u z d e f K J) := by rfl

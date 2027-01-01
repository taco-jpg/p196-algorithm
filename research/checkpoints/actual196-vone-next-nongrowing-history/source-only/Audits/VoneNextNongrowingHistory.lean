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

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
  Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode ↔
    (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl

example
    (t W b mode : Nat) (d e : Nat → Nat) (K : Nat) :
  P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory.SelectedGrowingHistory t W b mode d e K ↔
    (PreviousColumnRow t W d e K mode ∧ mode=1 ∧ b=1 ∧
    K+1=W ∧ 4≤W ∧ 3≤K ∧
    ∃ p q, p<2 ∧ q<2 ∧
      wordPrefix (columnSum e K) 3=[14,3+9*p,3+9*q] ∧
      OverflowTail [8,6] (segment (columnSum e K) 1 2) 14 1 1) := by rfl

example
    (t L w c u z : Nat) (d e f : Nat → Nat) (K J : Nat) :
  P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory.NongrowingGrowingHistory t L w c u z d e f K J ↔
    (PreviousColumnRow t L d e K 0 ∧
  PreviousColumnRow (t-1) K e f J 1 ∧
  Canonical (orbit 196 t) d L ∧ 6≤L ∧
  w<2 ∧ c<2 ∧ u<2 ∧ z<2 ∧ u≤w ∧
  wordPrefix (columnSum d L) 5=
    [10,16,13,6+w+9*c,1+w+u+9*z] ∧
  K=L ∧ J+1=K ∧ c=0 ∧ w=0 ∧ u=0 ∧
  wordPrefix (columnSum e K) 5=[5,8,6,13,4*z] ∧
  NoOverflow [10,16,13,6+w+9*c,1+w+u+9*z]
    (wordPrefix (columnSum e K) 5) 0 0 ∧
  ∃ p, p<2 ∧
    wordPrefix (columnSum f J) 5=[14,3+9*p,3,9,10+4*z] ∧
    OverflowTail [8,6,13,4*z]
      (segment (columnSum f J) 1 4) 14 1 1) := by rfl


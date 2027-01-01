import P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
set_option autoImplicit false
set_option Elab.async false

open P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory

example
    (w c u z : Nat) (wBit : w<2) (cBit : c<2)
    (uBit : u<2) (zBit : z<2) (s : List Nat)
    (history : NoOverflow
      [10,16,13,6+w+9*c,1+w+u+9*z] s 0 0) :
    s=[5,8,6,10+(6+w+9*c)/2,
      10*((6+w+9*c)%2)+(w+u+9*z)/2] := by
  exact P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory.ten_sixteen_thirteen_nongrowing_source w c u z wBit cBit uBit zBit s history
#print axioms P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory.ten_sixteen_thirteen_nongrowing_source

example
    (w c u z : Nat) (wBit : w<2) (cBit : c<2)
    (uBit : u<2) (zBit : z<2) (order : u≤w)
    (s : List Nat)
    (history : OverflowTail
      [8,6,10+(6+w+9*c)/2,
        10*((6+w+9*c)%2)+(w+u+9*z)/2] s 14 1 1) :
    c=0 ∧ w=0 ∧ u=0 ∧
      ∃ p, p<2 ∧ s=[3+9*p,3,9,10+4*z] := by
  exact P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory.five_eight_six_growing_fifth_restriction w c u z wBit cBit uBit zBit order s history
#print axioms P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory.five_eight_six_growing_fifth_restriction

example
    (t L w c u z : Nat) (d e f : Nat → Nat) (K J : Nat)
    (wBit : w<2) (cBit : c<2) (uBit : u<2) (zBit : z<2)
    (order : u≤w) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,16,13,6+w+9*c,1+w+u+9*z])
    (previous : PreviousColumnRow t L d e K 0)
    (earlier : PreviousColumnRow (t-1) K e f J 1) :
    NongrowingGrowingHistory t L w c u z d e f K J := by
  exact P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory.refine_supplied_ten_sixteen_thirteen_nongrowing_growing_history t L w c u z d e f K J wBit cBit uBit zBit order room can word previous earlier
#print axioms P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory.refine_supplied_ten_sixteen_thirteen_nongrowing_growing_history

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

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
  Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode ↔
    (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl


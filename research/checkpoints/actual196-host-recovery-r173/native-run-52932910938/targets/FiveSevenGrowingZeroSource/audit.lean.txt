import P196.Actual196NongrowthAdjacency.FiveSevenGrowingZeroSource

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterAncestry Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenNongrowingReturn (EarlierFourteen)
open Actual196FourteenSourceNineReturnSlice (FiveTwelveGrowingPorts)
open P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenEarlierFifths
open P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenGrowingFifths
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourHistory
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroThirteenExclusion
open P196.Actual196NongrowthAdjacency.FiveSevenGrowingZeroSource
set_option autoImplicit false
set_option Elab.async false

example
    (s K r m b c u v : Nat) (e : Nat → Nat) :
    ZeroSourceRoute s K r m b c u v e =
  (AZeroFourthHistory (s+7) (K+3) K 0 r b c u e ∧
    0<r+b+c ∧
    (b=0 →
      (r=0 ∧ c=1) ∨
      (r=1 ∧ c=0 ∧ m=1 ∧ u=0 ∧ v=0 ∧
        columnSum e K 4=9 ∧ 10≤K ∧ FourFourAncestry s K e))) := by
  rfl

example
    (t L p z r m : Nat) (d : Nat → Nat) :
    ZeroSourceGrowingHistory t L p z r m d =
  (wordPrefix (columnSum d L) 4 = [3,10+2*p,11+5*p+2*z,6+5*z+2*r] ∧
    6 ≤ L ∧ p < 2 ∧ z < 2 ∧ r < 2 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ a b c n, FiveTwelveGrowingPorts (columnSum e K) K a b c n ∧
        ThreeTenPlusGrowingCases (columnSum e K) p z r a b c n ∧
        ∃ v, v<2 ∧ v=DecimalDigits.carry (columnSum e K) (K-5) ∧
          GrowingFifthCases (columnSum e K) K p z r m a b c n v ∧
          (p=1 → z=1) ∧ (p=1 → EarlierFourteen (t-1) K) ∧
          columnSum d L 4=SecondFifth p r m ∧
          DecimalDigits.carry (columnSum d L) (L-5)=SecondUpperFive z m ∧
          (p=0 → a=0 → z=0 → ZeroSourceRoute (t-1) K r m b c n v e)) := by
  rfl

#print axioms P196.Actual196NongrowthAdjacency.FiveSevenGrowingZeroSource.zero_source_history_preserves_growing_history
example
    (t L p z r m : Nat) (d : Nat → Nat)
    (history : ZeroSourceGrowingHistory t L p z r m d) :
    GrowingFifthHistory t L p z r m d := by
  exact P196.Actual196NongrowthAdjacency.FiveSevenGrowingZeroSource.zero_source_history_preserves_growing_history t L p z r m d history

#print axioms P196.Actual196NongrowthAdjacency.FiveSevenGrowingZeroSource.refine_supplied_zero_source
example
    (t L p z r m : Nat) (d : Nat → Nat) (hm : m<2)
    (history : GrowingFifthHistory t L p z r m d) :
    GrowingFifthHistory t L p z r m d ∧ ZeroSourceGrowingHistory t L p z r m d := by
  exact P196.Actual196NongrowthAdjacency.FiveSevenGrowingZeroSource.refine_supplied_zero_source t L p z r m d hm history


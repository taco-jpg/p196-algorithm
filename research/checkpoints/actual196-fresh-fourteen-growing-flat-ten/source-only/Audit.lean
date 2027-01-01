import P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction
set_option autoImplicit false
set_option Elab.async false
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion
open P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction

example
    (t K J L x y : Nat) (d e f : Nat → Nat)
    (history : GrowingFlatTenHistory t K J L x y d e f) :
    FreshFourteenRestriction t K J L x y d e f := by
  exact P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction.refine_supplied_fresh_fourteen_growing_flat_ten t K J L x y d e f history
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction.refine_supplied_fresh_fourteen_growing_flat_ten

example
    (t K J L x y : Nat) (d e f : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction.GrowingFlatTenHistory t K J L x y d e f ↔
    (Canonical (orbit 196 t) d K ∧
  Canonical (orbit 196 (t+1)) e J ∧
  Canonical (orbit 196 (t+2)) f L ∧
  PreviousColumnRow (t+1) J e d K 1 ∧
  PreviousColumnRow (t+2) L f e J 0 ∧
  5≤L ∧ wordPrefix (columnSum f L) 3=[10,x,y] ∧
  (x=7 ∨ x=16) ∧ (y=1 ∨ y=2 ∨ y=10 ∨ y=11)) := by rfl

example
    (t K J L x y : Nat) (d e f : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction.FreshFourteenRestriction t K J L x y d e f ↔
    (GrowingFlatTenHistory t K J L x y d e f ∧
  K+1=J ∧ J=L ∧ 5≤K ∧ 6≤L ∧ x=16 ∧ (y=10 ∨ y=11) ∧
  ∃ r n z, r<2 ∧ n<2 ∧ z<2 ∧
    wordPrefix (columnSum d K) 3=[14,3,2+9*r] ∧
    wordPrefix (columnSum e J) 3=[5,8,5] ∧
    NoOverflow [10,16,y] [5,8,5] 0 0 ∧
    OverflowTail [8,5] [3,2+9*r] 14 1 1 ∧
    SevenColumn.carry 3 r=0 ∧
    SevenColumn.carry (2+9*r) n=r ∧
    SevenColumn.carry (2+9*r) 0=r ∧
    y=10+z ∧ SevenColumn.carry 5 z=0) := by rfl

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode ↔
    (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl


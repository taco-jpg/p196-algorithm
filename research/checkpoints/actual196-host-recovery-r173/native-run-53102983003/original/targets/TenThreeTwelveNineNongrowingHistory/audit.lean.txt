import P196.Actual196NongrowthAdjacency.TenThreeTwelveNineNongrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196TwoFourteenOuterOneZero (nine_low_one_high_zero_sources)
open P196.Actual196NongrowthAdjacency.TenThreeTwelveNineNongrowingHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[2,10,17,14,0]) : False :=
  actual_two_ten_seventeen_fourteen_zero_impossible t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.TenThreeTwelveNineNongrowingHistory.actual_two_ten_seventeen_fourteen_zero_impossible

example
    (t W K : Nat) (d e : Nat → Nat) (room : 6≤W)
    (word : wordPrefix (columnSum d W) 5=[10,3,12,9,3])
    (canE : Canonical (orbit 196 (t-1)) e K)
    (widthE : nextWidth (columnSum e K) K=W)
    (columnsE : ∀ i, i<W →
      nextColumns (columnSum e K) K i=columnSum d W i)
    (modeE : DecimalDigits.carry (columnSum e K) K=0) :
    K=W ∧ wordPrefix (columnSum e K) 5=[5,1,16,4,1] ∧
      ∃ f, Canonical (orbit 196 (t-2)) f W ∧
        nextWidth (columnSum f W) W=W ∧
        (∀ i, i<W → nextColumns (columnSum f W) W i=columnSum e W i) ∧
        DecimalDigits.carry (columnSum f W) W=0 ∧
        wordPrefix (columnSum f W) 5=[2,10,17,11,10] :=
  refine_same_actual_nongrowing_source t W K d e room word canE widthE columnsE modeE

#print axioms P196.Actual196NongrowthAdjacency.TenThreeTwelveNineNongrowingHistory.refine_same_actual_nongrowing_source

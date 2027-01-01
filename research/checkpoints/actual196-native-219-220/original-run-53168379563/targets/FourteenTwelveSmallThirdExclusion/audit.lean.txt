import P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.SevenSixSmallThirdExclusion
set_option autoImplicit false
set_option Elab.async false
open P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion

example
    (t W C : Nat) (d : Nat → Nat) (room : 5≤W) (small : C≤17)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[14,12,C]) : False := by
  exact P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion.actual_fourteen_twelve_small_third_impossible t W C d room small can word
#print axioms P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion.actual_fourteen_twelve_small_third_impossible

example
    (t W p : Nat) (d : Nat → Nat) (room : 5≤W) (pBit : p<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[14,3+9*p,3]) : p=0 := by
  exact P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion.actual_fourteen_selected_three_first_bit t W p d room pBit can word
#print axioms P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion.actual_fourteen_selected_three_first_bit


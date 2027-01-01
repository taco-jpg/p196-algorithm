import P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
set_option autoImplicit false
set_option Elab.async false

open P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit

example
    (t L : Nat) (d : Nat → Nat) (room : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 2=[11,18]) : False := by
  exact P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit.actual_eleven_eighteen_impossible t L d room can word
#print axioms P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit.actual_eleven_eighteen_impossible

example
    (t L b : Nat) (d : Nat → Nat) (bBit : b<2) (room : 3≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 3=[5,3,12+4*b]) : False := by
  exact P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit.actual_five_three_high_impossible t L b d bBit room can word
#print axioms P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit.actual_five_three_high_impossible

example
    (t L a b : Nat) (d e : Nat → Nat) (K : Nat)
    (aBit : a<2) (bBit : b<2) (room : 3≤L)
    (word : wordPrefix (columnSum d L) 3=[10,7+9*a,4+9*b])
    (previous : PreviousColumnRow t L d e K 0) :
    PreviousColumnRow t L d e K 0 ∧ K=L ∧ a=1 ∧
      wordPrefix (columnSum e K) 3=[5,8,2+4*b] := by
  exact P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit.refine_supplied_ten_seven_four_nongrowing_first_bit t L a b d e K aBit bBit room word previous
#print axioms P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit.refine_supplied_ten_seven_four_nongrowing_first_bit

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
  Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode ↔
    (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl

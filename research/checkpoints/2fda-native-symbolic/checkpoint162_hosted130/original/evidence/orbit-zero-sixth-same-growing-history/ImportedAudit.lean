import P196.Actual196NineThirteenNineZeroSixthGrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighSixthEarlier
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineZeroSixthEarlier
open Actual196TwoEightSevenTwoThreeElevenObstruction
open Actual196NineThirteenNineZeroSixthGrowing

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L v s : Nat) (x : Nat → Nat)
    (hs0 : s=0)
    (old : NineThirteenNineZeroSixthEarlierHistory t L v s x) :
    NineThirteenNineZeroSixthGrowingHistory t L v s x := by
  exact Actual196NineThirteenNineZeroSixthGrowing.refine_nine_thirteen_nine_zero_sixth_growing t L v s x hs0 old

example
    (t L v s : Nat) (x : Nat → Nat)
    (old : NineThirteenNineZeroSixthGrowingHistory t L v s x) :
    NineThirteenNineZeroSixthEarlierHistory t L v s x := by
  exact Actual196NineThirteenNineZeroSixthGrowing.nine_thirteen_nine_zero_sixth_growing_preserves t L v s x old

example
    (t L v : Nat) (x : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 6=[9,13,9,9,14,6+v]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
      K+1=L ∧ nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum x L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      NineThirteenNineGrowingFrame K v (columnSum e K) := by
  exact Actual196NineThirteenNineZeroSixthGrowing.actual_nine_thirteen_nine_zero_sixth_growing_predecessor t L v x hL hv hx hp

#print Actual196NineThirteenNineZeroSixthGrowing.refine_nine_thirteen_nine_zero_sixth_growing
#print axioms Actual196NineThirteenNineZeroSixthGrowing.refine_nine_thirteen_nine_zero_sixth_growing
#check @Actual196NineThirteenNineZeroSixthGrowing.refine_nine_thirteen_nine_zero_sixth_growing
#print Actual196NineThirteenNineZeroSixthGrowing.nine_thirteen_nine_zero_sixth_growing_preserves
#print axioms Actual196NineThirteenNineZeroSixthGrowing.nine_thirteen_nine_zero_sixth_growing_preserves
#check @Actual196NineThirteenNineZeroSixthGrowing.nine_thirteen_nine_zero_sixth_growing_preserves
#print Actual196NineThirteenNineZeroSixthGrowing.actual_nine_thirteen_nine_zero_sixth_growing_predecessor
#print axioms Actual196NineThirteenNineZeroSixthGrowing.actual_nine_thirteen_nine_zero_sixth_growing_predecessor
#check @Actual196NineThirteenNineZeroSixthGrowing.actual_nine_thirteen_nine_zero_sixth_growing_predecessor

#check @Actual196NineThirteenNineZeroSixthGrowing.refine_nine_thirteen_nine_zero_sixth_growing
#check @Actual196NineThirteenNineZeroSixthGrowing.nine_thirteen_nine_zero_sixth_growing_preserves
#check @Actual196NineThirteenNineZeroSixthGrowing.actual_nine_thirteen_nine_zero_sixth_growing_predecessor

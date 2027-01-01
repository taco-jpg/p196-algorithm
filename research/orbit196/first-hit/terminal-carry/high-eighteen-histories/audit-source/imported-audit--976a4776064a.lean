import P196.Actual196HighFourthEighteenNongrowingCut

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
open Actual196OneEightFourteenFourteenFifthBound
open Actual196HighFourthUpperFifthTailRestriction
open Actual196HighFourthUpperFifthGrowingTail
open Actual196FiveFourteenGrowingFifthPorts
open Actual196HighFourthUpperFifthGrowingFifthPorts
open Actual196HighFourthEighteenSharp
open Actual196HighFourthEighteenNongrowingCut

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthEighteenNongrowingCut.actual_one_eight_nine_nine_sixth_bound
example
    (t L A B : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hA : 13≤A) (hA15 : A≤15)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,8,9,9,A,B]) :
    A≤B+8 := by
  exact @Actual196HighFourthEighteenNongrowingCut.actual_one_eight_nine_nine_sixth_bound
    t L A B d hL hA hA15 hd hp
#print axioms Actual196HighFourthEighteenNongrowingCut.actual_one_eight_nine_nine_sixth_bound

#check @Actual196HighFourthEighteenNongrowingCut.same_actual_low_nine_two_maps_eighteen
example
    (t L C D : Nat) (f e r : Nat → Nat)
    (hL : 6≤L)
    (he : Canonical (orbit 196 (t-1)) e L)
    (hr : Canonical (orbit 196 ((t-1)-1)) r L)
    (hmapE : ∀ i, i<L → nextColumns (columnSum e L) L i=columnSum f L i)
    (hmapR : ∀ i, i<L → nextColumns (columnSum r L) L i=columnSum e L i)
    (hmodeE : DecimalDigits.carry (columnSum e L) L=0)
    (hmodeR : DecimalDigits.carry (columnSum r L) L=0)
    (hpf : wordPrefix (columnSum f L) 4=[5,14,9,9])
    (hpe : wordPrefix (columnSum e L) 4=[2,17,C,D])
    (hpr : wordPrefix (columnSum r L) 4=[1,8,9,9])
    (hcases : (C=4 ∧ D=4) ∨ (C=9 ∧ D=4) ∨ (C=9 ∧ D=9))
    (hsharp : (columnSum f L 4=13 ∧
        (columnSum f L 5=12 ∨ columnSum f L 5=17)) ∨
      (columnSum f L 4=18 ∧
        (columnSum f L 5=2 ∨ columnSum f L 5=7))) :
    wordPrefix (columnSum e L) 6=[2,17,9,9,8,13] ∧
    wordPrefix (columnSum r L) 6=[1,8,9,9,14,6] ∧
    columnSum f L 4=18 ∧ columnSum f L 5=7 := by
  exact @Actual196HighFourthEighteenNongrowingCut.same_actual_low_nine_two_maps_eighteen
    t L C D f e r hL he hr hmapE hmapR hmodeE hmodeR hpf hpe hpr hcases hsharp
#print axioms Actual196HighFourthEighteenNongrowingCut.same_actual_low_nine_two_maps_eighteen

#check @Actual196HighFourthEighteenNongrowingCut.refine_sixteen_twelve_eighteen_nongrowing_cut
example
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveEighteenGuardedAncestors t L H d) :
    SixteenTwelveEighteenNongrowingCutAncestors t L H d := by
  exact @Actual196HighFourthEighteenNongrowingCut.refine_sixteen_twelve_eighteen_nongrowing_cut
    t L H d old
#print axioms Actual196HighFourthEighteenNongrowingCut.refine_sixteen_twelve_eighteen_nongrowing_cut

#check @Actual196HighFourthEighteenNongrowingCut.refine_high_fourth_eighteen_nongrowing_cut
example
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthEighteenGuardedHistory t L b p d) :
    HighFourthEighteenNongrowingCutHistory t L b p d := by
  exact @Actual196HighFourthEighteenNongrowingCut.refine_high_fourth_eighteen_nongrowing_cut
    t L b p d old
#print axioms Actual196HighFourthEighteenNongrowingCut.refine_high_fourth_eighteen_nongrowing_cut

#check @Actual196HighFourthEighteenNongrowingCut.actual_fifteen_zero_seven_high_fourth_eighteen_nongrowing_cut
example
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthEighteenNongrowingCutHistory t L b p d := by
  exact @Actual196HighFourthEighteenNongrowingCut.actual_fifteen_zero_seven_high_fourth_eighteen_nongrowing_cut
    t L b p d hL hb hpbit hd hp
#print axioms Actual196HighFourthEighteenNongrowingCut.actual_fifteen_zero_seven_high_fourth_eighteen_nongrowing_cut

#check @Actual196HighFourthEighteenNongrowingCut.actual_one_eight_nine_nine_sixth_bound
#check @Actual196HighFourthEighteenNongrowingCut.same_actual_low_nine_two_maps_eighteen
#check @Actual196HighFourthEighteenNongrowingCut.refine_sixteen_twelve_eighteen_nongrowing_cut
#check @Actual196HighFourthEighteenNongrowingCut.refine_high_fourth_eighteen_nongrowing_cut
#check @Actual196HighFourthEighteenNongrowingCut.actual_fifteen_zero_seven_high_fourth_eighteen_nongrowing_cut

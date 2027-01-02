import P196.Actual196HighFourthLowerSixthNongrowingCut

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
open Actual196OneEightFourteenFourteenFifthBound
open Actual196HighFourthUpperFifthTailRestriction
open Actual196HighFourthUpperFifthGrowingTail
open Actual196FiveFourteenGrowingFifthPorts
open Actual196HighFourthUpperFifthGrowingFifthPorts
open Actual196HighFourthSelectedGenuineFifth
open Actual196HighFourthThirteenSeventeenSharp
open Actual196HighFourthThirteenSeventeenHistory
open Actual196HighFourthLowerSixthNongrowingCut

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthLowerSixthNongrowingCut.same_actual_low_nine_two_maps_lower_sixth
example
    (t L H C D : Nat) (f e r : Nat → Nat)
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
    (hsharp : SelectedLowerSixthPairs H (columnSum f L 4) (columnSum f L 5)) :
    wordPrefix (columnSum e L) 6=[2,17,9,9,8,13] ∧
    wordPrefix (columnSum r L) 6=[1,8,9,9,14,6] ∧
    columnSum f L 4=18 ∧
    ((H=13 ∧ columnSum f L 5=6) ∨ (H=17 ∧ columnSum f L 5=7)) := by
  exact @Actual196HighFourthLowerSixthNongrowingCut.same_actual_low_nine_two_maps_lower_sixth
    t L H C D f e r hL he hr hmapE hmapR hmodeE hmodeR hpf hpe hpr hcases hsharp
#print axioms Actual196HighFourthLowerSixthNongrowingCut.same_actual_low_nine_two_maps_lower_sixth

#check @Actual196HighFourthLowerSixthNongrowingCut.refine_sixteen_twelve_lower_sixth_nongrowing_cut
example
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveLowerSixthAncestors t L H d) :
    SixteenTwelveLowerSixthNongrowingCutAncestors t L H d := by
  exact @Actual196HighFourthLowerSixthNongrowingCut.refine_sixteen_twelve_lower_sixth_nongrowing_cut
    t L H d old
#print axioms Actual196HighFourthLowerSixthNongrowingCut.refine_sixteen_twelve_lower_sixth_nongrowing_cut

#check @Actual196HighFourthLowerSixthNongrowingCut.refine_high_fourth_lower_sixth_nongrowing_cut
example
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthLowerSixthHistory t L b p d) :
    HighFourthLowerSixthNongrowingCutHistory t L b p d := by
  exact @Actual196HighFourthLowerSixthNongrowingCut.refine_high_fourth_lower_sixth_nongrowing_cut
    t L b p d old
#print axioms Actual196HighFourthLowerSixthNongrowingCut.refine_high_fourth_lower_sixth_nongrowing_cut

#check @Actual196HighFourthLowerSixthNongrowingCut.actual_fifteen_zero_seven_high_fourth_lower_sixth_nongrowing_cut
example
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthLowerSixthNongrowingCutHistory t L b p d := by
  exact @Actual196HighFourthLowerSixthNongrowingCut.actual_fifteen_zero_seven_high_fourth_lower_sixth_nongrowing_cut
    t L b p d hL hb hpbit hd hp
#print axioms Actual196HighFourthLowerSixthNongrowingCut.actual_fifteen_zero_seven_high_fourth_lower_sixth_nongrowing_cut


#check @Actual196HighFourthLowerSixthNongrowingCut.same_actual_low_nine_two_maps_lower_sixth
#check @Actual196HighFourthLowerSixthNongrowingCut.refine_sixteen_twelve_lower_sixth_nongrowing_cut
#check @Actual196HighFourthLowerSixthNongrowingCut.refine_high_fourth_lower_sixth_nongrowing_cut
#check @Actual196HighFourthLowerSixthNongrowingCut.actual_fifteen_zero_seven_high_fourth_lower_sixth_nongrowing_cut

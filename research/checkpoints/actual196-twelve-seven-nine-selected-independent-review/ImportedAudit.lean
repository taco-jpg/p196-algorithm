import P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow OverflowTail)
open P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming
open P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation
set_option autoImplicit false
set_option Elab.async false
set_option pp.all true

#check P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation.actual196_twelve_seven_nine_selected_history
example
    (k W v : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hv : v=14 ∨ v=15 ∨ v=17 ∨ v=18)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[12,7,9,v]) :
    TwelveSevenNineHistory k W v d := by
  exact P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation.actual196_twelve_seven_nine_selected_history k W v d hW hv hcanon hprefix
#print axioms P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation.actual196_twelve_seven_nine_selected_history

#check P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation.five_eight_five_history_selected
example
    (k W r : Nat) (d : Nat → Nat) (hr : r<2)
    (base : FiveEightFiveFourEightHistory k W r d) :
    FiveEightFiveSelectedHistory k W r d := by
  exact P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation.five_eight_five_history_selected k W r d hr base
#print axioms P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation.five_eight_five_history_selected

#check P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation.actual196_five_eight_five_selected_history
example
    (k W r : Nat) (d : Nat → Nat) (hW : 4≤W) (hr : r<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[5,8,5,4+4*r]) :
    FiveEightFiveSelectedHistory k W r d := by
  exact P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation.actual196_five_eight_five_selected_history k W r d hW hr hcanon hprefix
#print axioms P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation.actual196_five_eight_five_selected_history

#print P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.SameGrowingFourStep
#print P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.CarryPorts
#print P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.FiveEightFiveFourEightHistory
#print P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.TenSixteenTenSelectedHistory
#print Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
#print P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation.TwelveSevenNineHistory
#print P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation.FiveEightFiveSelectedHistory

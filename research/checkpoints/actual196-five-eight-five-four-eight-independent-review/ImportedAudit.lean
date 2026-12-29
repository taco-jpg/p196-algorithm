import P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow OverflowTail)
open P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming
set_option autoImplicit false
set_option Elab.async false
set_option pp.all true

#check P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.actual196_five_eight_five_four_eight_history
example
    (k W r : Nat) (d : Nat → Nat) (hW : 4≤W) (hr : r<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[5,8,5,4+4*r]) :
    FiveEightFiveFourEightHistory k W r d := by
  exact P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.actual196_five_eight_five_four_eight_history k W r d hW hr hcanon hprefix
#print axioms P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.actual196_five_eight_five_four_eight_history

#check P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.actual196_ten_sixteen_ten_selected_history
example
    (k W v : Nat) (d : Nat → Nat) (hW : 4≤W)
    (hv : v=8 ∨ v=9 ∨ v=17)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[10,16,10,v]) :
    TenSixteenTenSelectedHistory k W v d := by
  exact P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.actual196_ten_sixteen_ten_selected_history k W v d hW hv hcanon hprefix
#print axioms P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.actual196_ten_sixteen_ten_selected_history

#print P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.SameGrowingFourStep
#print P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.CarryPorts
#print P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.FiveEightFiveFourEightHistory
#print P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming.TenSixteenTenSelectedHistory
#print Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep

import P196.Actual196HighFourthUpperFifthGrowingFifthPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196HighFourthUpperFifthGrowingFifthPorts
open Actual196HighFourthUpperFifthGrowingTail

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthUpperFifthGrowingFifthPorts.refine_five_fourteen_growing_fifth_ports
example
    (t L : Nat) (d : Nat → Nat)
    (old : FiveFourteenGenuineGrowingTailHistory t L d)
    (hL : 6≤L)
    (hp : wordPrefix (columnSum d L) 4=[5,14,9,9]) :
    FiveFourteenGenuineGrowingFifthPortHistory t L d := by
  exact @Actual196HighFourthUpperFifthGrowingFifthPorts.refine_five_fourteen_growing_fifth_ports
    t L d old hL hp
#print axioms Actual196HighFourthUpperFifthGrowingFifthPorts.refine_five_fourteen_growing_fifth_ports

#check @Actual196HighFourthUpperFifthGrowingFifthPorts.refine_sixteen_twelve_high_sixth_growing_fifth_ports
example
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveHighSixthGrowingTailAncestors t L H d) :
    SixteenTwelveHighSixthGrowingFifthPortAncestors t L H d := by
  exact @Actual196HighFourthUpperFifthGrowingFifthPorts.refine_sixteen_twelve_high_sixth_growing_fifth_ports
    t L H d old
#print axioms Actual196HighFourthUpperFifthGrowingFifthPorts.refine_sixteen_twelve_high_sixth_growing_fifth_ports

#check @Actual196HighFourthUpperFifthGrowingFifthPorts.refine_high_fourth_upper_fifth_growing_fifth_ports
example
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthUpperFifthGrowingTailHistory t L b p d) :
    HighFourthUpperFifthGrowingFifthPortHistory t L b p d := by
  exact @Actual196HighFourthUpperFifthGrowingFifthPorts.refine_high_fourth_upper_fifth_growing_fifth_ports
    t L b p d old
#print axioms Actual196HighFourthUpperFifthGrowingFifthPorts.refine_high_fourth_upper_fifth_growing_fifth_ports

#check @Actual196HighFourthUpperFifthGrowingFifthPorts.actual_fifteen_zero_seven_high_fourth_growing_fifth_ports
example
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthUpperFifthGrowingFifthPortHistory t L b p d := by
  exact @Actual196HighFourthUpperFifthGrowingFifthPorts.actual_fifteen_zero_seven_high_fourth_growing_fifth_ports
    t L b p d hL hb hpbit hd hp
#print axioms Actual196HighFourthUpperFifthGrowingFifthPorts.actual_fifteen_zero_seven_high_fourth_growing_fifth_ports


#check @Actual196HighFourthUpperFifthGrowingFifthPorts.refine_five_fourteen_growing_fifth_ports
#check @Actual196HighFourthUpperFifthGrowingFifthPorts.refine_sixteen_twelve_high_sixth_growing_fifth_ports
#check @Actual196HighFourthUpperFifthGrowingFifthPorts.refine_high_fourth_upper_fifth_growing_fifth_ports
#check @Actual196HighFourthUpperFifthGrowingFifthPorts.actual_fifteen_zero_seven_high_fourth_growing_fifth_ports

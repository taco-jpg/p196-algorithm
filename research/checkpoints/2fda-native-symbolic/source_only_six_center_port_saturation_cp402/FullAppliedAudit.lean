import P196.Actual196SixSelectedCenterPortFrontier
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t tI L N M V K0 W0 v : Nat)
    (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory t tI L N M V K0 W0 v i h g f e a p c s)
    (hL : 49≤L)
    (hi24 : columnSum i L 24=4) (hh24 : columnSum h L 24=9)
    (hg24 : columnSum g L 24=9) (hf24 : columnSum f L 24=18)
    (li24 : DecimalDigits.carry (columnSum i L) 24=0)
    (lh24 : DecimalDigits.carry (columnSum h L) 24=1)
    (lg24 : DecimalDigits.carry (columnSum g L) 24=0)
    (lf24 : DecimalDigits.carry (columnSum f L) 24=1)
    (ri25 : DecimalDigits.carry (columnSum i L) (L-25)=1)
    (rh25 : DecimalDigits.carry (columnSum h L) (L-25)=0)
    (rg25 : DecimalDigits.carry (columnSum g L) (L-25)=0)
    (rf25 : DecimalDigits.carry (columnSum f L) (L-25)=0) :
    FifteenEThreeTwelveSevenElevenActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    51≤L ∧ (L=51 → columnSum i L 25=10 ∧ columnSum h L 25=0 ∧
      columnSum g L 25=2 ∧ columnSum f L 25=4 ∧ columnSum e L 25=10) :=
  Actual196SixSelectedCenterPortFrontier.original_six_center_frontier t tI L N M V K0 W0 v i h g f e a p c s
    history hL hi24 hh24 hg24 hf24 li24 lh24 lg24 lf24 ri25 rh25 rg25 rf25

example : Actual196SixSelectedCenterPortFrontier.certificates.map (fun row => row.1) = List.range 256 ∧
    Actual196SixSelectedCenterPortFrontier.certificates.all Actual196SixSelectedCenterPortFrontier.checkPath = true :=
  Actual196SixSelectedCenterPortFrontier.relaxed_three_step_saturation

#check @Actual196SixSelectedCenterPortFrontier.original_six_center_frontier
#check @Actual196SixSelectedCenterPortFrontier.relaxed_three_step_saturation
#print axioms Actual196SixSelectedCenterPortFrontier.original_six_center_frontier
#print axioms Actual196SixSelectedCenterPortFrontier.relaxed_three_step_saturation

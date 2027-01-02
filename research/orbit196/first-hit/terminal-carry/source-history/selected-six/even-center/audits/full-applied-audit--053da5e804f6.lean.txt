import P196.Actual196SixSelectedEvenCenter
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t tI L N M V K0 W0 v : Nat)
    (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hw : L=52)
    (hi24 : columnSum i L 24=4)
    (hh24 : columnSum h L 24=9)
    (hg24 : columnSum g L 24=9)
    (hf24 : columnSum f L 24=18)
    (li24 : DecimalDigits.carry (columnSum i L) 24=0)
    (lh24 : DecimalDigits.carry (columnSum h L) 24=1)
    (lg24 : DecimalDigits.carry (columnSum g L) 24=0)
    (lf24 : DecimalDigits.carry (columnSum f L) 24=1)
    (ri25 : DecimalDigits.carry (columnSum i L) (L-25)=1)
    (rh25 : DecimalDigits.carry (columnSum h L) (L-25)=0)
    (rg25 : DecimalDigits.carry (columnSum g L) (L-25)=0)
    (rf25 : DecimalDigits.carry (columnSum f L) (L-25)=0) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum i L 25=10 ∧ columnSum h L 25=1 ∧
    columnSum g L 25=3 ∧ columnSum f L 25=6 ∧ columnSum e L 25=13 :=
  Actual196SixSelectedEvenCenter.original_six_even_center t tI L N M V K0 W0 v i h g f e a p c s
    history hw hi24 hh24 hg24 hf24 li24 lh24 lg24 lf24 ri25 rh25 rg25 rf25

#check @Actual196SixSelectedEvenCenter.original_six_even_center
#print axioms Actual196SixSelectedEvenCenter.original_six_even_center

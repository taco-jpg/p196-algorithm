import P196.Actual196SelectedOddNineExitFullTable
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
example
    (t tI L N M V K0 W0 v k : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hk21 : 21≤k) (hkL : k+1<L) (hodd : k%2=1)
    (hvalues : columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6)
    (hIL : DecimalDigits.carry (columnSum i L) k=1)
    (hHL : DecimalDigits.carry (columnSum h L) k=0)
    (hGL : DecimalDigits.carry (columnSum g L) k=1)
    (hFL : DecimalDigits.carry (columnSum f L) k=0)
    (hIR : DecimalDigits.carry (columnSum i L) (L-k)=0)
    (hHR : DecimalDigits.carry (columnSum h L) (L-k)=1)
    (hGR : DecimalDigits.carry (columnSum g L) (L-k)=0)
    (hFR : DecimalDigits.carry (columnSum f L) (L-k)=1)
    (hER : DecimalDigits.carry (columnSum e L) (L-k)=0)
    (run : ∀ m, 20≤m → m<k →
      columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
      columnSum f L m=9 ∧ columnSum e L m=9) :
    FifteenEThreeTwelveSevenElevenActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    21≤k ∧ k+1<L ∧ k%2=1 ∧
    (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
    DecimalDigits.carry (columnSum i L) k=1 ∧ DecimalDigits.carry (columnSum h L) k=0 ∧
    DecimalDigits.carry (columnSum g L) k=1 ∧ DecimalDigits.carry (columnSum f L) k=0 ∧
    DecimalDigits.carry (columnSum i L) (L-k)=0 ∧ DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
    DecimalDigits.carry (columnSum g L) (L-k)=0 ∧ DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
    DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
    (∀ m, 20≤m → m<k → columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
      columnSum f L m=9 ∧ columnSum e L m=9) ∧
    [columnSum i L k,
      columnSum h L k,
      columnSum g L k,
      columnSum f L k,
      columnSum e L k,
      DecimalDigits.carry (columnSum i L) (L-(k+1)),
      DecimalDigits.carry (columnSum h L) (L-(k+1)),
      DecimalDigits.carry (columnSum g L) (L-(k+1)),
      DecimalDigits.carry (columnSum f L) (L-(k+1)),
      DecimalDigits.carry (columnSum e L) (L-(k+1))] ∈ [
    [4,9,9,9,9,0,1,0,1,0],
    [5,12,5,11,2,1,1,0,0,0],
    [5,12,4,10,0,1,0,1,0,0],
    [5,12,5,12,4,1,1,1,0,0],
    [5,12,4,9,9,1,0,0,1,0],
    [5,12,5,11,3,1,1,0,1,0],
    [5,12,4,10,1,1,0,1,1,0],
    [5,12,5,12,5,1,1,1,1,0],
    [5,12,5,11,2,1,1,0,0,1],
    [5,12,4,10,0,1,0,1,0,1],
    [5,12,5,12,4,1,1,1,0,1],
    [5,12,5,11,3,1,1,0,1,1],
    [5,12,4,10,1,1,0,1,1,1],
    [5,12,5,12,5,1,1,1,1,1],
    [6,13,6,13,6,0,0,0,0,0],
    [6,13,6,14,8,0,0,1,0,0],
    [6,13,6,13,7,0,0,0,1,0],
    [6,14,9,9,9,1,1,0,1,0],
    [6,13,6,14,9,0,0,1,1,0],
    [6,13,6,13,6,0,0,0,0,1],
    [6,13,6,14,8,0,0,1,0,1],
    [6,13,6,13,7,0,0,0,1,1]
  ] :=
  Actual196SelectedOddNineExitFullTable.actual_selected_odd_exit_table t tI L N M V K0 W0 v k i h g f e a p c s
    history hk21 hkL hodd hvalues hIL hHL hGL hFL hIR hHR hGR hFR hER run
#check @Actual196SelectedOddNineExitFullTable.actual_selected_odd_exit_table
#print axioms Actual196SelectedOddNineExitFullTable.actual_selected_odd_exit_table

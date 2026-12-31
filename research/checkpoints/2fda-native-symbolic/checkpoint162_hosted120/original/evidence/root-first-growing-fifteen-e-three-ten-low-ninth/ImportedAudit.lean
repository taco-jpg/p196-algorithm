import P196.Actual196FirstGrowingFifteenEThreeTenLowNinth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196C2BOneLowSeventhTerminalActual
open Actual196FirstGrowingFifteenEThreeTenLowNinth

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000

example : ∀ (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (_ : FifteenEThreeNinthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (_ : I 7=10) (_ : I 8≤10),
    C 6=9 ∧ (C 7=12 ∨ C 7=13) := @Actual196FirstGrowingFifteenEThreeTenLowNinth.ten_low_ninth_terminal_columns

#print Actual196FirstGrowingFifteenEThreeTenLowNinth.ten_low_ninth_terminal_columns
#print axioms Actual196FirstGrowingFifteenEThreeTenLowNinth.ten_low_ninth_terminal_columns

example : ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (_ : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (_ : columnSum i L 7=10) (_ : columnSum i L 8≤10),
    columnSum s W0 5=7 ∧ ∃ r : Nat → Nat,
      Canonical (orbit 196 (t+6)) r V ∧
      wordPrefix (columnSum r V) 7=[9,14,18,16,4,3,0] := @Actual196FirstGrowingFifteenEThreeTenLowNinth.actual_ten_low_ninth_terminal

#print Actual196FirstGrowingFifteenEThreeTenLowNinth.actual_ten_low_ninth_terminal
#print axioms Actual196FirstGrowingFifteenEThreeTenLowNinth.actual_ten_low_ninth_terminal

example : ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (_ : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s),
    FifteenEThreeTenLowNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s := @Actual196FirstGrowingFifteenEThreeTenLowNinth.refine_ten_low_ninth_actual_history

#print Actual196FirstGrowingFifteenEThreeTenLowNinth.refine_ten_low_ninth_actual_history
#print axioms Actual196FirstGrowingFifteenEThreeTenLowNinth.refine_ten_low_ninth_actual_history

example : ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (_ : FifteenEThreeTenLowNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s),
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s := @Actual196FirstGrowingFifteenEThreeTenLowNinth.ten_low_ninth_actual_history_preserves

#print Actual196FirstGrowingFifteenEThreeTenLowNinth.ten_low_ninth_actual_history_preserves
#print axioms Actual196FirstGrowingFifteenEThreeTenLowNinth.ten_low_ninth_actual_history_preserves


#check @Actual196FirstGrowingFifteenEThreeTenLowNinth.ten_low_ninth_terminal_columns
#check @Actual196FirstGrowingFifteenEThreeTenLowNinth.actual_ten_low_ninth_terminal
#check @Actual196FirstGrowingFifteenEThreeTenLowNinth.refine_ten_low_ninth_actual_history
#check @Actual196FirstGrowingFifteenEThreeTenLowNinth.ten_low_ninth_actual_history_preserves

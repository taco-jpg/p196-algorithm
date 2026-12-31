import P196.Actual196C2BOneHighSeventhTerminalEight

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneEarlierFifthSuccessorScalar
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneLowSeventhTerminalActual
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196C2BOneHighSeventhTerminalEight

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000

example : ∀ (c7 b7 d7 r6 s6 rc8 rb8 rd8 rd7 rr6 rr7 : Nat)
    (_ : c7=14 ∨ c7=15)
    (_ : rc8≤1) (_ : rb8≤1) (_ : rd8≤1) (_ : rr7≤1)
    (_ : b7=SevenColumn.lowDigit c7 0+SevenColumn.lowDigit c7 rc8)
    (_ : SevenColumn.carry b7 rb8=1)
    (_ : d7=SevenColumn.lowDigit b7 1+SevenColumn.lowDigit b7 rb8)
    (_ : SevenColumn.carry d7 rd8=rd7)
    (_ : r6=SevenColumn.lowDigit 0 1+SevenColumn.lowDigit 0 rd7)
    (_ : SevenColumn.carry r6 rr7=rr6)
    (_ : s6=SevenColumn.lowDigit r6 0+SevenColumn.lowDigit 4 rr6),
    d7≤4 ∧ r6=1 ∧ rr6=0 ∧ s6=5 := @Actual196C2BOneHighSeventhTerminalEight.high_seventh_eight_scalar

#print Actual196C2BOneHighSeventhTerminalEight.high_seventh_eight_scalar
#print axioms Actual196C2BOneHighSeventhTerminalEight.high_seventh_eight_scalar

example : ∀ (V W : Nat) (C B D R S : Nat → Nat)
    (_ : OriginalJZeroSuccessorFrame V W C B D R S)
    (_ : C 6=9) (_ : C 7=14 ∨ C 7=15) (_ : S 5=8),
    R 5=4 ∧ R 6=1 ∧ S 6=5 := @Actual196C2BOneHighSeventhTerminalEight.original_high_seventh_terminal_eight

#print Actual196C2BOneHighSeventhTerminalEight.original_high_seventh_terminal_eight
#print axioms Actual196C2BOneHighSeventhTerminalEight.original_high_seventh_terminal_eight

example : ∀ (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (_ : FirstGrowingActualFrame t L N M V v e a p c)
    (_ : OriginalFifthActualSuccessorHistory t K W s)
    (_ : v=0) (_ : columnSum c V 6=9)
    (_ : columnSum c V 7=14 ∨ columnSum c V 7=15)
    (_ : columnSum s W 5=8),
    columnSum s W 6=5 ∧ ∃ r : Nat → Nat,
      Canonical (orbit 196 (t+6)) r V ∧
      wordPrefix (columnSum r V) 7=[9,14,18,16,4,4,1] := @Actual196C2BOneHighSeventhTerminalEight.actual_high_seventh_terminal_eight

#print Actual196C2BOneHighSeventhTerminalEight.actual_high_seventh_terminal_eight
#print axioms Actual196C2BOneHighSeventhTerminalEight.actual_high_seventh_terminal_eight

example : ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (_ : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (_ : columnSum i L 7=10) (_ : columnSum s W0 5=8),
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum i L 8=11 ∧ DecimalDigits.carry (columnSum i L) (L-9)=1 ∧
    columnSum h L 8=4 ∧ DecimalDigits.carry (columnSum h L) (L-9)=1 ∧
    columnSum g L 8=9 ∧ DecimalDigits.carry (columnSum g L) (L-9)=1 ∧
    columnSum s W0 6=5 ∧ ∃ r : Nat → Nat,
      Canonical (orbit 196 (t+6)) r V ∧
      wordPrefix (columnSum r V) 7=[9,14,18,16,4,4,1] := @Actual196C2BOneHighSeventhTerminalEight.actual_ten_terminal_eight_next

#print Actual196C2BOneHighSeventhTerminalEight.actual_ten_terminal_eight_next
#print axioms Actual196C2BOneHighSeventhTerminalEight.actual_ten_terminal_eight_next


#check @Actual196C2BOneHighSeventhTerminalEight.high_seventh_eight_scalar
#check @Actual196C2BOneHighSeventhTerminalEight.original_high_seventh_terminal_eight
#check @Actual196C2BOneHighSeventhTerminalEight.actual_high_seventh_terminal_eight
#check @Actual196C2BOneHighSeventhTerminalEight.actual_ten_terminal_eight_next

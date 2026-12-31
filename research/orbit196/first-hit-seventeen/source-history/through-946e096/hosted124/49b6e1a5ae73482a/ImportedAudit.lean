import P196.Actual196C2BOneFourteenEightTerminalObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneHighSeventhTerminalEight
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196C2BOneFourteenEightTerminalObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196C2BOneFourteenEightTerminalObstruction.original_fourteen_eight_impossible
example : ∀ (V W : Nat) (C B D R S : Nat → Nat),
    (OriginalJZeroSuccessorFrame V W C B D R S) →
    (C 6=9) →
    (C 7=14) →
    (C 8=8) →
    (S 5=8) →
    False :=
  Actual196C2BOneFourteenEightTerminalObstruction.original_fourteen_eight_impossible
#print axioms Actual196C2BOneFourteenEightTerminalObstruction.original_fourteen_eight_impossible

#check @Actual196C2BOneFourteenEightTerminalObstruction.actual_fourteen_eight_impossible
example : ∀ (t L N M V K W v : Nat) (e a p c s : Nat → Nat),
    (FirstGrowingActualFrame t L N M V v e a p c) →
    (OriginalFifthActualSuccessorHistory t K W s) →
    (v=0) →
    (columnSum c V 6=9) →
    (columnSum c V 7=14) →
    (columnSum c V 8=8) →
    (columnSum s W 5=8) →
    False :=
  Actual196C2BOneFourteenEightTerminalObstruction.actual_fourteen_eight_impossible
#print axioms Actual196C2BOneFourteenEightTerminalObstruction.actual_fourteen_eight_impossible


#check @Actual196C2BOneFourteenEightTerminalObstruction.original_fourteen_eight_impossible
#check @Actual196C2BOneFourteenEightTerminalObstruction.actual_fourteen_eight_impossible

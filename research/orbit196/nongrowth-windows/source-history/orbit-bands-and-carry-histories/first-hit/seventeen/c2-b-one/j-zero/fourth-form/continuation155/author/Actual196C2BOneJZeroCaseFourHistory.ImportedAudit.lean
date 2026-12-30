import P196.Actual196C2BOneJZeroCaseFourHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196C2BOneGrowingEarlier Actual196C2BOneGrowingSixths
open Actual196C2BOneFifthCoupling
open Actual196C2BOneGrowingTerminalIncoming
open Actual196C2BOneJZeroCaseFourObstruction
open Actual196C2BOneJZeroCaseFourHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L : Nat) (d : Nat → Nat)
    (_hL : 11≤L) (_ht : 0<t) (_hd : Canonical (orbit 196 t) d L)
    (_hr : DecimalDigits.carry (columnSum d L) (L-6)=0),
  SameTerminalCaseFourFree t L d :=
  Actual196C2BOneJZeroCaseFourHistory.actual_terminal_case_four_free

#check Actual196C2BOneJZeroCaseFourHistory.actual_terminal_case_four_free
#print axioms Actual196C2BOneJZeroCaseFourHistory.actual_terminal_case_four_free

example : ∀ (t L j u : Nat) (d : Nat → Nat)
    (_old : BOneGrowingTerminalHistory t L j u d),
  BOneGrowingTerminalCaseFourHistory t L j u d :=
  Actual196C2BOneJZeroCaseFourHistory.refine_bone_growing_terminal_case_four

#check Actual196C2BOneJZeroCaseFourHistory.refine_bone_growing_terminal_case_four
#print axioms Actual196C2BOneJZeroCaseFourHistory.refine_bone_growing_terminal_case_four

example : ∀ (t L j u : Nat) (d : Nat → Nat)
    (_history : BOneGrowingTerminalCaseFourHistory t L j u d),
  BOneGrowingTerminalHistory t L j u d :=
  Actual196C2BOneJZeroCaseFourHistory.bone_growing_terminal_case_four_preserves_history

#check Actual196C2BOneJZeroCaseFourHistory.bone_growing_terminal_case_four_preserves_history
#print axioms Actual196C2BOneJZeroCaseFourHistory.bone_growing_terminal_case_four_preserves_history

import P196.Actual196C2BOneTerminalZeroIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneTerminalIncomingCore
open Actual196C2BOneJZeroFirstZeroRestriction
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196C2BOneTerminalZeroIncoming

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 8≤L) (hv : v<2)
    (old : OneFourSevenFourGrowingHistory t L 0 (7+v) d) :
    OneFourSevenFourZeroRefinedHistory t L v d :=
  Actual196C2BOneTerminalZeroIncoming.refine_one_four_seven_four_zero_history t L v d hL hv old

example
    (t L v : Nat) (d : Nat → Nat)
    (h : OneFourSevenFourZeroRefinedHistory t L v d) :
    OneFourSevenFourGrowingHistory t L 0 (7+v) d :=
  Actual196C2BOneTerminalZeroIncoming.zero_refined_history_preserves_terminal_history t L v d h

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 8≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,4,7,4,5,7+v]) :
    OneFourSevenFourZeroRefinedHistory t L v d :=
  Actual196C2BOneTerminalZeroIncoming.actual_one_four_seven_four_zero_refined_history t L v d hL hv hd hp

#check @Actual196C2BOneTerminalZeroIncoming.refine_one_four_seven_four_zero_history
#print axioms Actual196C2BOneTerminalZeroIncoming.refine_one_four_seven_four_zero_history
#check @Actual196C2BOneTerminalZeroIncoming.zero_refined_history_preserves_terminal_history
#print axioms Actual196C2BOneTerminalZeroIncoming.zero_refined_history_preserves_terminal_history
#check @Actual196C2BOneTerminalZeroIncoming.actual_one_four_seven_four_zero_refined_history
#print axioms Actual196C2BOneTerminalZeroIncoming.actual_one_four_seven_four_zero_refined_history

#check @Actual196C2BOneTerminalZeroIncoming.refine_one_four_seven_four_zero_history
#check @Actual196C2BOneTerminalZeroIncoming.zero_refined_history_preserves_terminal_history
#check @Actual196C2BOneTerminalZeroIncoming.actual_one_four_seven_four_zero_refined_history

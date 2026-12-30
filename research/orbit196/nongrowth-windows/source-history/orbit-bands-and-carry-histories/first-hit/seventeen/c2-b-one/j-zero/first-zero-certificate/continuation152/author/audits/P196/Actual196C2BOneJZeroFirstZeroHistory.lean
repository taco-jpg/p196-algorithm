import P196.Actual196C2BOneJZeroFirstZeroHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196C2BOneGrowingEarlier Actual196C2BOneGrowingSixths
open Actual196C2BOneFifthCoupling
open Actual196C2BOneGrowingTerminalIncoming
open Actual196C2BOneJZeroFirstZeroRestriction
open Actual196C2BOneJZeroFirstZeroHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L u v : Nat) (d : Nat → Nat) (_hu : u<2) (_hv : v<2)
    (_old : OneFourSevenFourGrowingHistory t L u (7+3*u+v) d),
    OneFourSevenFourJZeroFirstZeroHistory t L u v d :=
  Actual196C2BOneJZeroFirstZeroHistory.refine_one_four_seven_four_jzero_first_zero

example : ∀ (t L u v : Nat) (d : Nat → Nat)
    (_history : OneFourSevenFourJZeroFirstZeroHistory t L u v d),
    OneFourSevenFourGrowingHistory t L u (7+3*u+v) d :=
  Actual196C2BOneJZeroFirstZeroHistory.one_four_seven_four_jzero_first_zero_preserves_history

example : ∀ (t L j u : Nat) (d : Nat → Nat)
    (_old : BOneGrowingTerminalHistory t L j u d),
    BOneGrowingTerminalFirstZeroHistory t L j u d :=
  Actual196C2BOneJZeroFirstZeroHistory.refine_bone_growing_terminal_first_zero

example : ∀ (t L j u : Nat) (d : Nat → Nat)
    (_history : BOneGrowingTerminalFirstZeroHistory t L j u d),
    BOneGrowingTerminalHistory t L j u d :=
  Actual196C2BOneJZeroFirstZeroHistory.bone_growing_terminal_first_zero_preserves_history

#check Actual196C2BOneJZeroFirstZeroHistory.refine_one_four_seven_four_jzero_first_zero
#print axioms Actual196C2BOneJZeroFirstZeroHistory.refine_one_four_seven_four_jzero_first_zero
#check Actual196C2BOneJZeroFirstZeroHistory.one_four_seven_four_jzero_first_zero_preserves_history
#print axioms Actual196C2BOneJZeroFirstZeroHistory.one_four_seven_four_jzero_first_zero_preserves_history
#check Actual196C2BOneJZeroFirstZeroHistory.refine_bone_growing_terminal_first_zero
#print axioms Actual196C2BOneJZeroFirstZeroHistory.refine_bone_growing_terminal_first_zero
#check Actual196C2BOneJZeroFirstZeroHistory.bone_growing_terminal_first_zero_preserves_history
#print axioms Actual196C2BOneJZeroFirstZeroHistory.bone_growing_terminal_first_zero_preserves_history

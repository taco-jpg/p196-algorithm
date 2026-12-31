import P196.Actual196C2BOneLowSeventhTerminalCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneLowSeventhTerminalScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀
    (V W : Nat) (C B D R S : Nat → Nat)
    (_ : OriginalJZeroSuccessorFrame V W C B D R S)
    (_ : C 6=9) (_ : C 7=12 ∨ C 7=13) ,
R 5=3 ∧ R 6=0 ∧ S 5=7 :=
  @Actual196C2BOneLowSeventhTerminalCoupling.original_low_seventh_terminal_fields

#check @Actual196C2BOneLowSeventhTerminalCoupling.original_low_seventh_terminal_fields
#print axioms Actual196C2BOneLowSeventhTerminalCoupling.original_low_seventh_terminal_fields

#check @Actual196C2BOneLowSeventhTerminalCoupling.original_low_seventh_terminal_fields

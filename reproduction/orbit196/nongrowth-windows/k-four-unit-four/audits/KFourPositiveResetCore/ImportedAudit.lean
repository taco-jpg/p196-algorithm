import P196.Direct196Nongrowth.KFourPositiveResetCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap Direct196Nongrowth
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveResetCore
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hR : ResetGuard q L i) (h2 : q i=2) :
    4≤q (i+1) ∧ q (i+1)≠5 ∧ q (i+1)≠6  := by
  exact @Direct196Nongrowth.KFourPositiveResetCore.two_reset_next_restriction q L i hR h2

#print axioms Direct196Nongrowth.KFourPositiveResetCore.two_reset_next_restriction

example (q : Nat → Nat) (L i : Nat)
    (hR : ResetGuard q L i) (h3 : q i=3) : q (i+1)≠9  := by
  exact @Direct196Nongrowth.KFourPositiveResetCore.three_reset_next_not_nine q L i hR h3

#print axioms Direct196Nongrowth.KFourPositiveResetCore.three_reset_next_not_nine


open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap Direct196Nongrowth
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveResetCore
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveResetCore.ResetGuard q L i


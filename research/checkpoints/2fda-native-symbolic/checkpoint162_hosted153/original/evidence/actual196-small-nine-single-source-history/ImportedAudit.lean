import P196.Actual196SmallNineSingleSourceHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196SmallNineSingleSourceHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L) :
    SmallNineSingleSourceHistory t L d :=
  actual_small_nine_single_source t L d hL hd

#print axioms Actual196SmallNineSingleSourceHistory.actual_small_nine_single_source

#check @Actual196SmallNineSingleSourceHistory.actual_small_nine_single_source

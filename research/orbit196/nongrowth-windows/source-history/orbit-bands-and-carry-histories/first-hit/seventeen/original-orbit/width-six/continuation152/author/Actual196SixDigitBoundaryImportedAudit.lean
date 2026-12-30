import P196.Actual196SixDigitBoundary

open Lychrel196 DecimalDigits SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t : Nat) (d : Nat → Nat)
    (_hd : Canonical (orbit 196 t) d 6), t = 7 :=
  Actual196SixDigitBoundary.actual_width_six_time_exact

#check @Actual196SixDigitBoundary.actual_width_six_time_exact
#print axioms Actual196SixDigitBoundary.actual_width_six_time_exact

example : ∀ (t : Nat) (d : Nat → Nat)
    (_hd : Canonical (orbit 196 t) d 6),
    wordPrefix (columnSum d 6) 6 = [9,16,7,7,16,9] :=
  Actual196SixDigitBoundary.actual_width_six_prefix

#check @Actual196SixDigitBoundary.actual_width_six_prefix
#print axioms Actual196SixDigitBoundary.actual_width_six_prefix

example : ∀ (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (_hL : 6 ≤ L) (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 6 = p)
    (_hne : p ≠ [9,16,7,7,16,9]), 7 ≤ L :=
  Actual196SixDigitBoundary.actual_six_noninitial_prefix_width

#check @Actual196SixDigitBoundary.actual_six_noninitial_prefix_width
#print axioms Actual196SixDigitBoundary.actual_six_noninitial_prefix_width

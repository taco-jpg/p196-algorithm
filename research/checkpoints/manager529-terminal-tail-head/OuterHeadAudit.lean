import P196.Direct196Nongrowth.TerminalTailOuterHead
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTailOuterHead
set_option autoImplicit false
set_option Elab.async false

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hcG : carry u L = 1)
    (hcE : carry (nextColumns u L) (L + 1) = 0)
    (hcQ : carry (nextColumns (nextColumns u L) (L + 1)) (L + 1) = 0)
    (hD : nextColumns (nextColumns (nextColumns u L) (L + 1)) (L + 1) 0 ≤ 9) :
    u 0 = 10 ∨ u 0 = 11 :=
  physical_tail100_source_head u L hu hcG hcE hcQ hD

#check @physical_tail100_source_head
#print axioms physical_tail100_source_head

example
    (t L : Nat) (g : Nat → Nat)
    (hg : Canonical (orbit 196 t) g L)
    (hcG : carry (columnSum g L) L = 1)
    (hcE : carry (nextColumns (columnSum g L) L) (L + 1) = 0)
    (hcQ : carry (nextColumns (nextColumns (columnSum g L) L) (L + 1)) (L + 1) = 0)
    (hD : nextColumns (nextColumns (nextColumns (columnSum g L) L) (L + 1)) (L + 1) 0 ≤ 9) :
    columnSum g L 0 = 10 ∨ columnSum g L 0 = 11 :=
  canonical196_tail100_source_head t L g hg hcG hcE hcQ hD

#check @canonical196_tail100_source_head
#print axioms canonical196_tail100_source_head


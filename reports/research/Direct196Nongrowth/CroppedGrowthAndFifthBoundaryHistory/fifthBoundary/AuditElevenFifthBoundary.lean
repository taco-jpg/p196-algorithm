import P196.Direct196Nongrowth.ElevenFifthSamePredecessors
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFifthSamePredecessors
set_option autoImplicit false
set_option Elab.async false

example (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hBoundary : r = 4 ∨ r = 9)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    FifthHistory a e V W L r := by
  exact numeric_after_five_four_or_nine n t hn ht a e d V W L r ha he hd hL hBoundary hcurrent

#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_five_four_or_nine

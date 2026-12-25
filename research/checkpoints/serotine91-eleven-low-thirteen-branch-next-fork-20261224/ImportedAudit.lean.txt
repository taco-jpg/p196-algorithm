import P196.Direct196Nongrowth.ElevenLowThirteenBranchNextFork

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    SevenColumn.prefixPredecessors [15,8,14,17,9] = [[7,14,6,18,14]] ∧
    (SevenColumn.prefixPredecessors [7,14,6,18,14]).all
      (fun w => decide (w ∈ ([[16,16,9,8,6],[16,16,9,8,15]] : List Word))) = true :=
  P196.Direct196Nongrowth.ElevenLowThirteenBranchNextFork.checked_rows

example
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [15,8,14,17,9]) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 = [7,14,6,18,14] ∧
      carry (columnSum e W) W = 0 ∧ L = W :=
  P196.Direct196Nongrowth.ElevenLowThirteenBranchNextFork.numeric_first_nongrowth n t ht e d W L he hd hL hcurrent

example
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [7,14,6,18,14]) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 ∈ ([[16,16,9,8,6],[16,16,9,8,15]] : List Word) ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.ElevenLowThirteenBranchNextFork.numeric_second_growth n t ht e d W L he hd hL hcurrent

#print axioms P196.Direct196Nongrowth.ElevenLowThirteenBranchNextFork.checked_rows
#print axioms P196.Direct196Nongrowth.ElevenLowThirteenBranchNextFork.numeric_first_nongrowth
#print axioms P196.Direct196Nongrowth.ElevenLowThirteenBranchNextFork.numeric_second_growth

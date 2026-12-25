import P196.Direct196Nongrowth.ElevenLowThirteenBranchHistory

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    ([[13,9,8,7,16],[13,9,8,7,15]] : List Word).all (fun p => (SevenColumn.prefixPredecessors p).all (fun w =>
      decide (w = [6,14,13,13,7] ∨ w ∈ ([[6,9,14,3,8],[6,9,14,3,7],[3,7,6,16,13],[15,8,5,17,9],[15,17,5,17,9],[15,17,14,17,9]] : List Word)))) = true ∧
    (SevenColumn.prefixPredecessors [6,14,13,13,7]).all (fun w =>
      decide (w = [15,8,14,17,9] ∨ w ∈ ([[6,9,14,3,8],[6,9,14,3,7],[3,7,6,16,13],[15,8,5,17,9],[15,17,5,17,9],[15,17,14,17,9]] : List Word))) = true :=
  P196.Direct196Nongrowth.ElevenLowThirteenBranchHistory.checked_rows

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ ([[13,9,8,7,16],[13,9,8,7,15]] : List Word)) :
    10 ≤ W ∧ wordPrefix (columnSum e W) 5 = [6,14,13,13,7] ∧
      carry (columnSum e W) W = 0 ∧ L = W :=
  P196.Direct196Nongrowth.ElevenLowThirteenBranchHistory.numeric_first_nongrowth n t hn ht e d W L he hd hL hcurrent

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [6,14,13,13,7]) :
    10 ≤ W ∧ wordPrefix (columnSum e W) 5 = [15,8,14,17,9] ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.ElevenLowThirteenBranchHistory.numeric_second_growth n t hn ht e d W L he hd hL hcurrent

#print axioms P196.Direct196Nongrowth.ElevenLowThirteenBranchHistory.checked_rows
#print axioms P196.Direct196Nongrowth.ElevenLowThirteenBranchHistory.numeric_first_nongrowth
#print axioms P196.Direct196Nongrowth.ElevenLowThirteenBranchHistory.numeric_second_growth

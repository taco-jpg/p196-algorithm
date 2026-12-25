import P196.Direct196Nongrowth.ElevenLowThirdGrowthHistory

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    SevenColumn.prefixPredecessors [15,7,6,4,9] = [[7,13,12,11,14]] ∧
    (SevenColumn.prefixPredecessors [7,13,12,11,14]).all (fun w =>
      decide (w ∈ ([[16,15,15,5,9],[16,15,15,5,18],[16,15,15,14,18]] : List Word) ∨ w ∈ ([[3,16,15,15,6],[16,6,6,5,9],[16,6,6,5,18],[16,6,6,14,18],[16,6,15,5,9],[16,6,15,5,18],[16,6,15,14,18],[16,15,6,5,9],[16,15,6,5,18],[16,15,6,14,18]] : List Word))) = true ∧
    ([[16,15,15,5,9],[16,15,15,5,18],[16,15,15,14,18]] : List Word).all (fun w => decide (w.length = 5 ∧ w.getD 0 0 = 16)) = true :=
  P196.Direct196Nongrowth.ElevenLowThirdGrowthHistory.checked_rows

example
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [15,7,6,4,9]) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 = [7,13,12,11,14] ∧
      carry (columnSum e W) W = 0 ∧ L = W :=
  P196.Direct196Nongrowth.ElevenLowThirdGrowthHistory.numeric_first_nongrowth n t ht e d W L he hd hL hcurrent

example
    (n t : Nat) (hn : 0 < n) (ht : 13 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [7,13,12,11,14]) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 ∈ ([[16,15,15,5,9],[16,15,15,5,18],[16,15,15,14,18]] : List Word) ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.ElevenLowThirdGrowthHistory.numeric_second_growth n t hn ht e d W L he hd hL hcurrent

#print axioms P196.Direct196Nongrowth.ElevenLowThirdGrowthHistory.checked_rows
#print axioms P196.Direct196Nongrowth.ElevenLowThirdGrowthHistory.numeric_first_nongrowth
#print axioms P196.Direct196Nongrowth.ElevenLowThirdGrowthHistory.numeric_second_growth

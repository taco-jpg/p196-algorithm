import P196.Direct196Nongrowth.ElevenLowForcedGrowthHistory

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    SevenColumn.prefixPredecessors [13,7,8,2,9] = [[6,13,13,10,14]] ∧
    (SevenColumn.prefixPredecessors [6,13,13,10,14]).all (fun w =>
      decide (w = [15,7,6,4,9] ∨ w ∈ ([[3,6,16,14,16],[15,7,15,4,9],[15,16,6,4,9],[15,16,15,4,9]] : List Word))) = true :=
  P196.Direct196Nongrowth.ElevenLowForcedGrowthHistory.checked_rows

example
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [13,7,8,2,9]) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 = [6,13,13,10,14] ∧
      carry (columnSum e W) W = 0 ∧ L = W :=
  P196.Direct196Nongrowth.ElevenLowForcedGrowthHistory.numeric_first_nongrowth n t ht e d W L he hd hL hcurrent

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [6,13,13,10,14]) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 = [15,7,6,4,9] ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.ElevenLowForcedGrowthHistory.numeric_second_growth n t hn ht e d W L he hd hL hcurrent

#print axioms P196.Direct196Nongrowth.ElevenLowForcedGrowthHistory.checked_rows
#print axioms P196.Direct196Nongrowth.ElevenLowForcedGrowthHistory.numeric_first_nongrowth
#print axioms P196.Direct196Nongrowth.ElevenLowForcedGrowthHistory.numeric_second_growth

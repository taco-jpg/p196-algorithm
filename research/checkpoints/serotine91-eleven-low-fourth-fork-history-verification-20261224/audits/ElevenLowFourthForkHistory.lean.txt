import P196.Direct196Nongrowth.ElevenLowFourthForkHistory

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    ([[16,15,15,5,9],[16,15,15,5,18],[16,15,15,14,18]] : List Word).all (fun w => decide
      (P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true ∧
        (SevenColumn.prefixPredecessors w).all
          (fun u => decide ((w,u) ∈ ([([16,15,15,5,9],[8,7,17,12,4]),([16,15,15,5,9],[8,7,17,12,9]),([16,15,15,5,18],[8,7,17,12,8]),([16,15,15,14,18],[8,7,17,16,18])] : List (Word × Word)))) = true)) = true ∧
    ([([16,15,15,5,9],[8,7,17,12,4]),([16,15,15,5,9],[8,7,17,12,9]),([16,15,15,5,18],[8,7,17,12,8]),([16,15,15,14,18],[8,7,17,16,18])] : List (Word × Word)).all (fun p => decide
      (p.2.getD 0 0 = 8 ∧ p.2 ∈ ([[8,7,17,12,4],[8,7,17,12,9],[8,7,17,12,8],[8,7,17,16,18]] : List Word))) = true ∧
    ([[8,7,17,12,4],[8,7,17,12,9],[8,7,17,12,8],[8,7,17,16,18]] : List Word).all (fun w => decide
      (P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true ∧
        (SevenColumn.prefixPredecessors w).all
          (fun u => decide ((w,u) ∈ ([([8,7,17,12,4],[17,9,7,14,9]),([8,7,17,12,9],[4,3,18,15,14]),([8,7,17,12,9],[17,9,7,5,4]),([8,7,17,12,9],[17,9,7,5,13]),([8,7,17,12,9],[17,9,7,14,4]),([8,7,17,12,9],[17,9,7,14,13]),([8,7,17,12,8],[4,3,18,15,13]),([8,7,17,12,8],[17,9,7,5,3]),([8,7,17,12,8],[17,9,7,5,12]),([8,7,17,12,8],[17,9,7,14,3]),([8,7,17,12,8],[17,9,7,14,12]),([8,7,17,16,18],[17,9,7,9,9]),([8,7,17,16,18],[17,9,7,18,18])] : List (Word × Word)) ∨
            u ∈ ([[4,3,18,15,11],[4,3,18,17,18]] : List Word))) = true)) = true ∧
    ([([8,7,17,12,4],[17,9,7,14,9]),([8,7,17,12,9],[4,3,18,15,14]),([8,7,17,12,9],[17,9,7,5,4]),([8,7,17,12,9],[17,9,7,5,13]),([8,7,17,12,9],[17,9,7,14,4]),([8,7,17,12,9],[17,9,7,14,13]),([8,7,17,12,8],[4,3,18,15,13]),([8,7,17,12,8],[17,9,7,5,3]),([8,7,17,12,8],[17,9,7,5,12]),([8,7,17,12,8],[17,9,7,14,3]),([8,7,17,12,8],[17,9,7,14,12]),([8,7,17,16,18],[17,9,7,9,9]),([8,7,17,16,18],[17,9,7,18,18])] : List (Word × Word)).all (fun p => decide
      (p.2.getD 0 0 = 4 ∨ p.2.getD 0 0 = 17)) = true :=
  P196.Direct196Nongrowth.ElevenLowFourthForkHistory.checked_rows

example
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ ([[16,15,15,5,9],[16,15,15,5,18],[16,15,15,14,18]] : List Word)) :
    6 ≤ W ∧
      (wordPrefix (columnSum d L) 5,wordPrefix (columnSum e W) 5) ∈ ([([16,15,15,5,9],[8,7,17,12,4]),([16,15,15,5,9],[8,7,17,12,9]),([16,15,15,5,18],[8,7,17,12,8]),([16,15,15,14,18],[8,7,17,16,18])] : List (Word × Word)) ∧
      wordPrefix (columnSum e W) 5 ∈ ([[8,7,17,12,4],[8,7,17,12,9],[8,7,17,12,8],[8,7,17,16,18]] : List Word) ∧
      carry (columnSum e W) W = 0 ∧ L = W :=
  P196.Direct196Nongrowth.ElevenLowFourthForkHistory.numeric_first_nongrowth n t ht e d W L he hd hL hcurrent

example
    (n t : Nat) (hn : 0 < n) (ht : 8 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ ([[8,7,17,12,4],[8,7,17,12,9],[8,7,17,12,8],[8,7,17,16,18]] : List Word)) :
    6 ≤ W ∧
      (wordPrefix (columnSum d L) 5,wordPrefix (columnSum e W) 5) ∈ ([([8,7,17,12,4],[17,9,7,14,9]),([8,7,17,12,9],[4,3,18,15,14]),([8,7,17,12,9],[17,9,7,5,4]),([8,7,17,12,9],[17,9,7,5,13]),([8,7,17,12,9],[17,9,7,14,4]),([8,7,17,12,9],[17,9,7,14,13]),([8,7,17,12,8],[4,3,18,15,13]),([8,7,17,12,8],[17,9,7,5,3]),([8,7,17,12,8],[17,9,7,5,12]),([8,7,17,12,8],[17,9,7,14,3]),([8,7,17,12,8],[17,9,7,14,12]),([8,7,17,16,18],[17,9,7,9,9]),([8,7,17,16,18],[17,9,7,18,18])] : List (Word × Word)) ∧
      ((columnSum e W 0 = 4 ∧ carry (columnSum e W) W = 0 ∧ L = W) ∨
       (columnSum e W 0 = 17 ∧ carry (columnSum e W) W = 1 ∧ L = W+1)) :=
  P196.Direct196Nongrowth.ElevenLowFourthForkHistory.numeric_second_fork n t hn ht e d W L he hd hL hcurrent

#print axioms P196.Direct196Nongrowth.ElevenLowFourthForkHistory.checked_rows
#print axioms P196.Direct196Nongrowth.ElevenLowFourthForkHistory.numeric_first_nongrowth
#print axioms P196.Direct196Nongrowth.ElevenLowFourthForkHistory.numeric_second_fork

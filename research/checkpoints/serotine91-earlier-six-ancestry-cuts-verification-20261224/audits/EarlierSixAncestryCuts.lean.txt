import P196.Direct196Nongrowth.EarlierSixAncestryCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example : P196.Direct196Nongrowth.EarlierSixAncestryCuts.newRankTree.All (fun p r =>
    (SevenColumn.prefixPredecessors p).all (fun w => (match (match lookup P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree (w.take 5) with | some oldRank => some oldRank | none => lookup P196.Direct196Nongrowth.EarlierSixAncestryCuts.newRankTree w) with | none => false | some savedRank => decide (savedRank < r))) = true) :=
  P196.Direct196Nongrowth.EarlierSixAncestryCuts.checked_new_rows

example : P196.Direct196Nongrowth.EarlierSixAncestryCuts.newRankTree.All (fun w _r => w.length = 6 ∧ w ≠ w.reverse) :=
  P196.Direct196Nongrowth.EarlierSixAncestryCuts.checked_new_widths

example (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 6 ≤ L →
      (match lookup P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree (([columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5]).take 5) with | some oldRank => some oldRank | none => lookup P196.Direct196Nongrowth.EarlierSixAncestryCuts.newRankTree ([columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5])) = some r → t ≤ r :=
  P196.Direct196Nongrowth.EarlierSixAncestryCuts.numeric_time_le_mixed_rank n hn t

example :
    ([([9,16,11,9,7,2],[[18,7,4,5,11,0],[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]),([9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]),([9,16,11,9,7,3],[[18,7,4,5,11,1],[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]),([9,16,11,9,7,12],[[18,16,13,5,2,9]]),([9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]),([9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]),([9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]])] : List (Word × List Word)).all (fun item => (SevenColumn.prefixPredecessors item.1).all (fun q => decide
      (q.take 5 ∈ ([[18,7,4,14,2],[18,7,4,14,11],[18,7,13,5,2],[18,7,13,5,11],[18,7,13,14,2],[18,7,13,14,11],[18,16,4,5,2],[18,16,4,5,11],[18,16,4,14,2],[18,16,4,14,11],[18,16,13,14,2],[18,16,13,14,11],[18,7,4,5,15],[18,7,4,14,6],[18,7,4,14,15],[18,7,13,5,6],[18,7,13,5,15],[18,7,13,14,6],[18,7,13,14,15],[18,16,4,5,6],[18,16,4,5,15],[18,16,4,14,6],[18,16,4,14,15],[18,16,13,14,6],[18,16,13,14,15]] : List Word) ∨ q.take 5 ∈ ([[4,18,5,4,13],[4,18,5,4,15]] : List Word) ∨
        (match (match lookup P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree (q.take 5) with | some oldRank => some oldRank | none => lookup P196.Direct196Nongrowth.EarlierSixAncestryCuts.newRankTree q) with | none => false | some savedRank => decide (savedRank ≤ 4)) = true ∨ q ∈ item.2))) = true ∧
    ([([9,16,11,9,7,2],[[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]),([9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]),([9,16,11,9,7,3],[[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]),([9,16,11,9,7,12],[[18,16,13,5,2,9]]),([9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]),([9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]),([9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]])] : List (Word × List Word)).all (fun item => (SevenColumn.prefixPredecessors item.1).all (fun q => decide
      (q.take 5 ∈ ([[18,7,4,14,2],[18,7,4,14,11],[18,7,13,5,2],[18,7,13,5,11],[18,7,13,14,2],[18,7,13,14,11],[18,16,4,5,2],[18,16,4,5,11],[18,16,4,14,2],[18,16,4,14,11],[18,16,13,14,2],[18,16,13,14,11],[18,7,4,5,15],[18,7,4,14,6],[18,7,4,14,15],[18,7,13,5,6],[18,7,13,5,15],[18,7,13,14,6],[18,7,13,14,15],[18,16,4,5,6],[18,16,4,5,15],[18,16,4,14,6],[18,16,4,14,15],[18,16,13,14,6],[18,16,13,14,15]] : List Word) ∨ q.take 5 ∈ ([[4,18,5,4,13],[4,18,5,4,15]] : List Word) ∨
        (match (match lookup P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree (q.take 5) with | some oldRank => some oldRank | none => lookup P196.Direct196Nongrowth.EarlierSixAncestryCuts.newRankTree q) with | none => false | some savedRank => decide (savedRank ≤ 8)) = true ∨ q ∈ item.2))) = true :=
  P196.Direct196Nongrowth.EarlierSixAncestryCuts.checked_remaining_rows

example
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W) (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (p : Word) (options : List Word)
    (hp : (p,options) ∈ ([([9,16,11,9,7,2],[[18,7,4,5,11,0],[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]),([9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]),([9,16,11,9,7,3],[[18,7,4,5,11,1],[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]),([9,16,11,9,7,12],[[18,16,13,5,2,9]]),([9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]),([9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]),([9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]])] : List (Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    6 ≤ W ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4,columnSum e W 5] ∈ options ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.EarlierSixAncestryCuts.numeric_after_six_remaining n t hn ht e d W L he hd hL p options hp hcurrent

example
    (n t : Nat) (hn : 0 < n) (ht : 10 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W) (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (p : Word) (options : List Word)
    (hp : (p,options) ∈ ([([9,16,11,9,7,2],[[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]),([9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]),([9,16,11,9,7,3],[[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]),([9,16,11,9,7,12],[[18,16,13,5,2,9]]),([9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]),([9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]),([9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]])] : List (Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    6 ≤ W ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4,columnSum e W 5] ∈ options ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.EarlierSixAncestryCuts.numeric_after_ten_remaining n t hn ht e d W L he hd hL p options hp hcurrent

#print axioms P196.Direct196Nongrowth.EarlierSixAncestryCuts.checked_new_rows
#print axioms P196.Direct196Nongrowth.EarlierSixAncestryCuts.checked_new_widths
#print axioms P196.Direct196Nongrowth.EarlierSixAncestryCuts.numeric_time_le_mixed_rank
#print axioms P196.Direct196Nongrowth.EarlierSixAncestryCuts.checked_remaining_rows
#print axioms P196.Direct196Nongrowth.EarlierSixAncestryCuts.numeric_after_six_remaining
#print axioms P196.Direct196Nongrowth.EarlierSixAncestryCuts.numeric_after_ten_remaining

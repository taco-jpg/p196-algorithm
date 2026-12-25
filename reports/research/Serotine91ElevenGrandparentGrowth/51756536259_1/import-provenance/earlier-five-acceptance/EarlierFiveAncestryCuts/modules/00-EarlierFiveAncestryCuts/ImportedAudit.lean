import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example : CheckedRows P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree SevenColumn.prefixPredecessors :=
  P196.Direct196Nongrowth.EarlierFiveAncestryCuts.checked_rows

example :
    P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree.All (fun w _r => w.length = 5 ∧ decide ((w[0]! ≠ w[4]! ∨ w[1]! ≠ w[3]! ∨ w[2]! % 2 ≠ 0) ∧ (w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!)) = true) :=
  P196.Direct196Nongrowth.EarlierFiveAncestryCuts.checked_widths

example : ([[18,7,4,14,2],[18,7,4,14,11],[18,7,13,5,2],[18,7,13,5,11],[18,7,13,14,2],[18,7,13,14,11],[18,16,4,5,2],[18,16,4,5,11],[18,16,4,14,2],[18,16,4,14,11],[18,16,13,14,2],[18,16,13,14,11],[18,7,4,5,15],[18,7,4,14,6],[18,7,4,14,15],[18,7,13,5,6],[18,7,13,5,15],[18,7,13,14,6],[18,7,13,14,15],[18,16,4,5,6],[18,16,4,5,15],[18,16,4,14,6],[18,16,4,14,15],[18,16,13,14,6],[18,16,13,14,15]] : List Word).all (checkInitial P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree 4) = true :=
  P196.Direct196Nongrowth.EarlierFiveAncestryCuts.checked_initials

example (tree : RankTree)
    (hrows : CheckedRows tree SevenColumn.prefixPredecessors)
    (hwidths : tree.All (fun w _r => w.length = 5 ∧ decide ((w[0]! ≠ w[4]! ∨ w[1]! ≠ w[3]! ∨ w[2]! % 2 ≠ 0) ∧ (w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!)) = true))
    (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 5 ≤ L →
      lookup tree ([columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]) = some r →
      t ≤ r :=
  P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank tree hrows hwidths n hn t

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ ([columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4] ∈ ([[18,7,4,14,2],[18,7,4,14,11],[18,7,13,5,2],[18,7,13,5,11],[18,7,13,14,2],[18,7,13,14,11],[18,16,4,5,2],[18,16,4,5,11],[18,16,4,14,2],[18,16,4,14,11],[18,16,13,14,2],[18,16,13,14,11],[18,7,4,5,15],[18,7,4,14,6],[18,7,4,14,15],[18,7,13,5,6],[18,7,13,5,15],[18,7,13,14,6],[18,7,13,14,15],[18,16,4,5,6],[18,16,4,5,15],[18,16,4,14,6],[18,16,4,14,15],[18,16,13,14,6],[18,16,13,14,15]] : List Word)) :=
  P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_after_five_no_cut_prefix n t hn ht d L hd hL

example :
    ([([9,16,11,9,7],[[18,7,4,5,2],[18,7,4,5,11],[18,16,13,5,2],[18,16,13,5,11]]),([9,16,11,9,11],[[18,7,4,5,6],[18,16,13,5,6],[18,16,13,5,15]])] : List (Word × List Word)).all (fun item => (SevenColumn.prefixPredecessors item.1).all
      (fun q => decide (q ∈ ([[18,7,4,14,2],[18,7,4,14,11],[18,7,13,5,2],[18,7,13,5,11],[18,7,13,14,2],[18,7,13,14,11],[18,16,4,5,2],[18,16,4,5,11],[18,16,4,14,2],[18,16,4,14,11],[18,16,13,14,2],[18,16,13,14,11],[18,7,4,5,15],[18,7,4,14,6],[18,7,4,14,15],[18,7,13,5,6],[18,7,13,5,15],[18,7,13,14,6],[18,7,13,14,15],[18,16,4,5,6],[18,16,4,5,15],[18,16,4,14,6],[18,16,4,14,15],[18,16,13,14,6],[18,16,13,14,15]] : List Word) ∨
        q ∈ ([[4,18,5,4,13],[4,18,5,4,15]] : List Word) ∨ q ∈ item.2))) = true :=
  P196.Direct196Nongrowth.EarlierFiveAncestryCuts.checked_remaining_rows

example
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) (p : Word) (options : List Word)
    (hp : (p,options) ∈ ([([9,16,11,9,7],[[18,7,4,5,2],[18,7,4,5,11],[18,16,13,5,2],[18,16,13,5,11]]),([9,16,11,9,11],[[18,7,4,5,6],[18,16,13,5,6],[18,16,13,5,15]])] : List (Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4] = p) :
    6 ≤ W ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4] ∈ options ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_after_six_remaining n t hn ht e d W L he hd hL p options hp hcurrent

#print axioms P196.Direct196Nongrowth.EarlierFiveAncestryCuts.checked_rows
#print axioms P196.Direct196Nongrowth.EarlierFiveAncestryCuts.checked_widths
#print axioms P196.Direct196Nongrowth.EarlierFiveAncestryCuts.checked_initials
#print axioms P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
#print axioms P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_after_five_no_cut_prefix
#print axioms P196.Direct196Nongrowth.EarlierFiveAncestryCuts.checked_remaining_rows
#print axioms P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_after_six_remaining

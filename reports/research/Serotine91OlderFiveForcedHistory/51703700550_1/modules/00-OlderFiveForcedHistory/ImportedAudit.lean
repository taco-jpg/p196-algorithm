import P196.Direct196Nongrowth.OlderFiveForcedHistory

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example : ([([18,16,13,5,15],[9,8,6,12,17]),([9,8,6,12,17],[4,14,2,16,8]),([4,14,2,16,8],[2,7,1,8,4]),([2,7,1,8,4],[1,3,10,13,11])] : List (Word × Word)).all (fun item => decide
      (SevenColumn.prefixPredecessors item.1 = [item.2] ∧
      item.1.length = 5 ∧ item.2.length = 5 ∧
      item.2[0]! ≠ item.2[4]! ∧ (10 < item.1[0]! ∨ item.2[0]! ≤ 8))) = true :=
  P196.Direct196Nongrowth.OlderFiveForcedHistory.checked_forced_rows

example
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (hp : (p,s) ∈ ([([18,16,13,5,15],[9,8,6,12,17]),([9,8,6,12,17],[4,14,2,16,8]),([4,14,2,16,8],[2,7,1,8,4]),([2,7,1,8,4],[1,3,10,13,11])] : List (Word × Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4] = p) :
    6 ≤ W ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4] = s ∧
      carry (columnSum e W) W = 0 ∧ L = W :=
  P196.Direct196Nongrowth.OlderFiveForcedHistory.numeric_forced_nongrowth n t ht e d W L he hd hL p s hp hcurrent

example
    (n t : Nat) (ht : 4 ≤ t)
    (a b c e d : Nat → Nat) (A B C W L : Nat)
    (ha : Canonical (orbit n (t-4)) a A)
    (hb : Canonical (orbit n (t-3)) b B)
    (hc : Canonical (orbit n (t-2)) c C)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4] = [18,16,13,5,15]) :
    6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ W ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4] = [1,3,10,13,11] ∧
  [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4] = [2,7,1,8,4] ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4] = [4,14,2,16,8] ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4] = [9,8,6,12,17] ∧
  A = L ∧ B = L ∧ C = L ∧ W = L ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e W) W = 0 :=
  P196.Direct196Nongrowth.OlderFiveForcedHistory.numeric_four_nongrowth n t ht a b c e d A B C W L ha hb hc he hd hL hcurrent

example
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4] = [18,16,13,5,15]) :
    ∃ (a b c e : Nat → Nat) (A B C W : Nat),
      Canonical (orbit n (t-4)) a A ∧
      Canonical (orbit n (t-3)) b B ∧
      Canonical (orbit n (t-2)) c C ∧
      Canonical (orbit n (t-1)) e W ∧
      6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ W ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4] = [1,3,10,13,11] ∧
  [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4] = [2,7,1,8,4] ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4] = [4,14,2,16,8] ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4] = [9,8,6,12,17] ∧
  A = L ∧ B = L ∧ C = L ∧ W = L ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e W) W = 0 :=
  P196.Direct196Nongrowth.OlderFiveForcedHistory.numeric_four_nongrowth_exists n t hn ht d L hd hL hcurrent

#print axioms P196.Direct196Nongrowth.OlderFiveForcedHistory.checked_forced_rows
#print axioms P196.Direct196Nongrowth.OlderFiveForcedHistory.numeric_forced_nongrowth
#print axioms P196.Direct196Nongrowth.OlderFiveForcedHistory.numeric_four_nongrowth
#print axioms P196.Direct196Nongrowth.OlderFiveForcedHistory.numeric_four_nongrowth_exists

import P196.Direct196Nongrowth.FocusedSixGrandparents

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

#print axioms P196.Direct196Nongrowth.FocusedSixGrandparents.checked_grandparent_rows
#print axioms P196.Direct196Nongrowth.FocusedSixGrandparents.numeric_after_six
#print axioms P196.Direct196Nongrowth.FocusedSixGrandparents.numeric_after_six_exists

example : ([([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]]),([1,7,15,11,4,5],[10,6,9,2,2,3],[[9,16,11,9,11,10]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[[9,16,11,9,11,11]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[[9,16,11,9,11,12]])] : List (Word × Word × List Word)).all (fun item =>
    (SevenColumn.prefixPredecessors item.2.1).all (fun q =>
      decide (q ∈ ([[5,3,4,10,18,4],[5,3,4,10,18,9],[5,3,4,11,0,11],[9,16,2,0,2,1],[9,16,2,0,2,10],[9,16,2,0,11,1],[9,16,2,0,11,10],[9,16,11,0,2,1],[9,16,11,0,2,10],[9,16,11,0,11,1],[9,16,11,0,11,10],[9,16,11,9,11,1],[5,3,4,11,0,12],[9,16,2,0,2,2],[9,16,2,0,2,11],[9,16,2,0,11,2],[9,16,2,0,11,11],[9,16,11,0,2,2],[9,16,11,0,2,11],[9,16,11,0,11,2],[9,16,11,0,11,11],[9,16,11,9,11,2],[9,16,2,0,2,3],[9,16,2,0,2,12],[9,16,2,0,11,3],[9,16,2,0,11,12],[9,16,11,0,2,3],[9,16,11,0,2,12],[9,16,11,0,11,3],[9,16,11,0,11,12],[9,16,11,9,11,3]] : List Word) ∨ q ∈ item.2.2))) = true :=
  P196.Direct196Nongrowth.FocusedSixGrandparents.checked_grandparent_rows

example : ∀ (n t : Nat), 0 < n → 6 ≤ t →
    ∀ (a e d : Nat → Nat) (V W L : Nat),
    Canonical (orbit n (t-2)) a V → Canonical (orbit n (t-1)) e W →
    Canonical (orbit n t) d L → 6 ≤ L →
    ∀ (p s : Word) (options : List Word),
    (p,s,options) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]]),([1,7,15,11,4,5],[10,6,9,2,2,3],[[9,16,11,9,11,10]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[[9,16,11,9,11,11]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[[9,16,11,9,11,12]])] : List (Word × Word × List Word)) →
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p →
    6 ≤ V ∧ 6 ≤ W ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4,columnSum e W 5] = s ∧
      [columnSum a V 0,columnSum a V 1,columnSum a V 2,columnSum a V 3,columnSum a V 4,columnSum a V 5] ∈ options ∧ W = V+1 ∧ L = W+1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 :=
  P196.Direct196Nongrowth.FocusedSixGrandparents.numeric_after_six

example : ∀ (n t : Nat), 0 < n → 6 ≤ t →
    ∀ (d : Nat → Nat) (L : Nat), Canonical (orbit n t) d L → 6 ≤ L →
    ∀ (p s : Word) (options : List Word),
    (p,s,options) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]]),([1,7,15,11,4,5],[10,6,9,2,2,3],[[9,16,11,9,11,10]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[[9,16,11,9,11,11]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[[9,16,11,9,11,12]])] : List (Word × Word × List Word)) →
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p →
    ∃ (a e : Nat → Nat) (V W : Nat),
      Canonical (orbit n (t-2)) a V ∧ Canonical (orbit n (t-1)) e W ∧
      6 ≤ V ∧ 6 ≤ W ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4,columnSum e W 5] = s ∧
      [columnSum a V 0,columnSum a V 1,columnSum a V 2,columnSum a V 3,columnSum a V 4,columnSum a V 5] ∈ options ∧ W = V+1 ∧ L = W+1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 :=
  P196.Direct196Nongrowth.FocusedSixGrandparents.numeric_after_six_exists

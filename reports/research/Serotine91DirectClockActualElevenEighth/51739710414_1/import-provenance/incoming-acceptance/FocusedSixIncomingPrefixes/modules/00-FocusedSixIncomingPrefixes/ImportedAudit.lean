import P196.Direct196Nongrowth.FocusedSixIncomingPrefixes

open DecimalDigits FoldedDecimal Lychrel196
open SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example : ([([1,7,15,10,9,8],[10,6,9,1,17,9]),([1,7,15,10,9,9],[10,6,9,1,17,10]),([1,7,15,11,4,5],[10,6,9,2,2,3]),([1,7,15,11,4,6],[10,6,9,2,2,4]),([1,7,15,11,4,7],[10,6,9,2,2,5])] : List (Word × Word)).all (fun pair =>
    (SevenColumn.prefixPredecessors pair.1).all (fun q => decide
      (q.take 3 ≠ [10,6,9] ∨ q ∈ ([[10,6,9,1,8,0],[10,6,9,1,8,1],[10,6,9,1,8,10],[10,6,9,1,17,1],[10,6,9,2,2,12],[10,6,9,2,11,3],[10,6,9,2,11,12],[10,6,9,2,11,4],[10,6,9,2,11,13],[10,6,9,2,11,5],[10,6,9,2,11,14]] : List Word) ∨
        (q = [10,6,9,1,17,0] ∨ q = [10,6,9,2,2,13] ∨ q = [10,6,9,2,2,14]) ∨
        q = pair.2))) = true := P196.Direct196Nongrowth.FocusedSixIncomingPrefixes.checked_focus_rows

example : ∀ (n t : Nat), 0 < n → 6 ≤ t →
    ∀ (e d : Nat → Nat) (W L : Nat),
    Canonical (orbit n (t-1)) e W → Canonical (orbit n t) d L → 6 ≤ L →
    ∀ (p wanted : Word), (p,wanted) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9]),([1,7,15,10,9,9],[10,6,9,1,17,10]),([1,7,15,11,4,5],[10,6,9,2,2,3]),([1,7,15,11,4,6],[10,6,9,2,2,4]),([1,7,15,11,4,7],[10,6,9,2,2,5])] : List (Word × Word)) →
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p →
    6 ≤ W ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4,columnSum e W 5] = wanted := P196.Direct196Nongrowth.FocusedSixIncomingPrefixes.numeric_after_six

example : ∀ (n t : Nat), 0 < n → 6 ≤ t →
    ∀ (d : Nat → Nat) (L : Nat), Canonical (orbit n t) d L → 6 ≤ L →
    ∀ (p wanted : Word), (p,wanted) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9]),([1,7,15,10,9,9],[10,6,9,1,17,10]),([1,7,15,11,4,5],[10,6,9,2,2,3]),([1,7,15,11,4,6],[10,6,9,2,2,4]),([1,7,15,11,4,7],[10,6,9,2,2,5])] : List (Word × Word)) →
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p →
    ∃ (e : Nat → Nat) (W : Nat), Canonical (orbit n (t-1)) e W ∧
      6 ≤ W ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4,columnSum e W 5] = wanted := P196.Direct196Nongrowth.FocusedSixIncomingPrefixes.numeric_after_six_exists

#print axioms P196.Direct196Nongrowth.FocusedSixIncomingPrefixes.checked_focus_rows
#print axioms P196.Direct196Nongrowth.FocusedSixIncomingPrefixes.numeric_after_six
#print axioms P196.Direct196Nongrowth.FocusedSixIncomingPrefixes.numeric_after_six_exists

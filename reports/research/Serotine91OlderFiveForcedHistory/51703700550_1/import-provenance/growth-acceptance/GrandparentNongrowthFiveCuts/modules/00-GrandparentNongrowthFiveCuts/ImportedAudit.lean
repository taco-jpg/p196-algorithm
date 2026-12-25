import P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example : CheckedRows P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.rankTree SevenColumn.prefixPredecessors := P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.checked_rows

example : P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.rankTree.All (fun w _r => w.length = 5 ∧
    decide ((w[0]! ≠ w[4]! ∨ w[1]! ≠ w[3]! ∨ w[2]! % 2 ≠ 0) ∧
      (w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!)) = true) := P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.checked_widths

example : ([[4,18,5,4,13],[4,18,5,4,15]] : List Word).all (checkInitial P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.rankTree 2) = true := P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.checked_initials

example : ∀ (n t : Nat), 0 < n → 3 ≤ t → ∀ (d : Nat → Nat) (L : Nat),
    Canonical (orbit n t) d L → 5 ≤ L →
    ¬ ([columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4] ∈ ([[4,18,5,4,13],[4,18,5,4,15]] : List Word)) := P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.numeric_after_three_no_cut_prefix

example : ([[9,16,11,9,7],[9,16,11,9,11]] : List Word).all (fun p =>
    (SevenColumn.prefixPredecessors p).all (fun q =>
      decide (q ∈ ([[4,18,5,4,13],[4,18,5,4,15]] : List Word) ∨ q[0]! = 18))) = true := P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.checked_incoming_rows

example : ∀ (n t : Nat), 0 < n → 4 ≤ t →
    ∀ (e d : Nat → Nat) (W L : Nat),
    Canonical (orbit n (t-1)) e W → Canonical (orbit n t) d L → 5 ≤ L →
    ([columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4] ∈ ([[9,16,11,9,7],[9,16,11,9,11]] : List Word)) →
    6 ≤ W ∧ columnSum e W 0 = 18 ∧ carry (columnSum e W) W = 1 ∧ L = W+1 := P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.numeric_after_four_growth

#print axioms P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.checked_rows
#print axioms P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.checked_widths
#print axioms P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.checked_initials
#print axioms P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.numeric_after_three_no_cut_prefix
#print axioms P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.checked_incoming_rows
#print axioms P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts.numeric_after_four_growth

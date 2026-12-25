import P196.Direct196Nongrowth.Prefix1715SamePredecessor

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false

example : ∀ (n t : Nat), 0 < n → 5 ≤ t → ∀ (e d : Nat → Nat) (W L : Nat),
    Canonical (orbit n (t-1)) e W → Canonical (orbit n t) d L → 4 ≤ L →
    columnSum d L 0 = 1 → columnSum d L 1 = 7 → columnSum d L 2 = 15 →
    columnSum d L 3 ≤ 17 →
    (4 ≤ W ∧ L = W+1 ∧ carry (columnSum e W) W = 1 ∧
      columnSum e W 0 = 10 ∧ columnSum e W 1 = 6 ∧ columnSum e W 2 = 9 ∧
      columnSum e W 3 + 9 = columnSum d L 3 ∧
      carry (columnSum e W) 1 = 1 ∧ carry (columnSum e W) 2 = 0 ∧
      carry (columnSum e W) 3 = 0 ∧ carry (columnSum e W) 4 = 0 ∧
      carry (columnSum e W) (W-1) = 0 ∧ carry (columnSum e W) (W-2) = 0 ∧
      carry (columnSum e W) (W-3) = 0) :=
  P196.Direct196Nongrowth.Prefix1715SamePredecessor.numeric_after_five

example : ∀ (n t : Nat), 0 < n → 5 ≤ t → ∀ (d : Nat → Nat) (L : Nat),
    Canonical (orbit n t) d L → 4 ≤ L →
    columnSum d L 0 = 1 → columnSum d L 1 = 7 → columnSum d L 2 = 15 →
    columnSum d L 3 ≤ 17 →
    ∃ (e : Nat → Nat) (W : Nat), Canonical (orbit n (t-1)) e W ∧
      (4 ≤ W ∧ L = W+1 ∧ carry (columnSum e W) W = 1 ∧
      columnSum e W 0 = 10 ∧ columnSum e W 1 = 6 ∧ columnSum e W 2 = 9 ∧
      columnSum e W 3 + 9 = columnSum d L 3 ∧
      carry (columnSum e W) 1 = 1 ∧ carry (columnSum e W) 2 = 0 ∧
      carry (columnSum e W) 3 = 0 ∧ carry (columnSum e W) 4 = 0 ∧
      carry (columnSum e W) (W-1) = 0 ∧ carry (columnSum e W) (W-2) = 0 ∧
      carry (columnSum e W) (W-3) = 0) :=
  P196.Direct196Nongrowth.Prefix1715SamePredecessor.numeric_after_five_exists

example : ∀ (t : Nat) (e d : Nat → Nat) (W L : Nat),
    Canonical (orbit 196 (t-1)) e W → Canonical (orbit 196 t) d L → 4 ≤ L →
    columnSum d L 0 = 1 → columnSum d L 1 = 7 → columnSum d L 2 = 15 →
    columnSum d L 3 ≤ 17 →
    (4 ≤ W ∧ L = W+1 ∧ carry (columnSum e W) W = 1 ∧
      columnSum e W 0 = 10 ∧ columnSum e W 1 = 6 ∧ columnSum e W 2 = 9 ∧
      columnSum e W 3 + 9 = columnSum d L 3 ∧
      carry (columnSum e W) 1 = 1 ∧ carry (columnSum e W) 2 = 0 ∧
      carry (columnSum e W) 3 = 0 ∧ carry (columnSum e W) 4 = 0 ∧
      carry (columnSum e W) (W-1) = 0 ∧ carry (columnSum e W) (W-2) = 0 ∧
      carry (columnSum e W) (W-3) = 0) :=
  P196.Direct196Nongrowth.Prefix1715SamePredecessor.actual196_same_predecessor

#print axioms P196.Direct196Nongrowth.Prefix1715SamePredecessor.numeric_after_five
#print axioms P196.Direct196Nongrowth.Prefix1715SamePredecessor.numeric_after_five_exists
#print axioms P196.Direct196Nongrowth.Prefix1715SamePredecessor.actual196_same_predecessor

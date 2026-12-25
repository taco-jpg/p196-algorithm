import P196.Actual196NongrowthAdjacency.IncomingFifteenSixFifteenNine
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
#check (P196.Actual196NongrowthAdjacency.IncomingFifteenSixFifteenNine.nongrowing_inverse :
  ∀ (q : Nat → Nat) (L e : Nat),
    Admissible L q → 4 ≤ L → e ≤ 1 → carry q L = 0 →
    nextColumns q L 0 = 15 →
    nextColumns q L 1 = 6 + 9 * e →
    nextColumns q L 2 = 15 →
    nextColumns q L 3 = 9 →
    nextWidth q L = L ∧
      ∃ z : Nat, z ≤ 1 ∧ z ≤ e ∧
        q 0 = 7 ∧ q 1 = 13 + 4 * e ∧ q 2 = 7 + 10 * e ∧ q 3 = 4 + 5 * z ∧
        carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = e ∧ carry q 4 = z ∧
        carry q (L - 1) = 1 ∧ carry q (L - 2) = e ∧
        carry q (L - 3) = 0 ∧ carry q (L - 4) + e = 1)
#print axioms P196.Actual196NongrowthAdjacency.IncomingFifteenSixFifteenNine.nongrowing_inverse

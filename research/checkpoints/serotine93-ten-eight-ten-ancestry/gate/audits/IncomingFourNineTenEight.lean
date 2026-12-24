import P196.Actual196NongrowthAdjacency.IncomingFourNineTenEight
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
#check (P196.Actual196NongrowthAdjacency.IncomingFourNineTenEight.next_four_nine_ten_eight_iff :
  ∀     (q : Nat → Nat) (L : Nat) (_ha : Admissible L q),
   (4 ≤ nextWidth q L ∧
      nextColumns q L 0 = 4 ∧ nextColumns q L 1 = 9 ∧
      nextColumns q L 2 = 10 ∧ nextColumns q L 3 = 8) ↔
    ((carry q L = 0 ∧ 9 ≤ L ∧
       q 0 = 2 ∧ q 1 = 4 ∧ q 2 = 15 ∧ q 3 = 3 ∧
       carry q (L - 1) = 0 ∧ carry q (L - 2) = 1 ∧
       carry q (L - 3) = 0 ∧ carry q (L - 4) = 1) ∨
     (carry q L = 1 ∧ 7 ≤ L ∧ q 0 = 13 ∧
       ((q 1 = 5 ∧ carry q (L - 1) = 0) ∨
        (q 1 = 14 ∧ carry q (L - 1) = 1)) ∧
       ((q 2 = 5 ∧ carry q (L - 2) = 0) ∨
        (q 2 = 14 ∧ carry q (L - 2) = 1)) ∧
       ((q 3 = 3 ∧ carry q (L - 3) = 0) ∨
        (q 3 = 12 ∧ carry q (L - 3) = 1)))))
#print axioms P196.Actual196NongrowthAdjacency.IncomingFourNineTenEight.next_four_nine_ten_eight_iff

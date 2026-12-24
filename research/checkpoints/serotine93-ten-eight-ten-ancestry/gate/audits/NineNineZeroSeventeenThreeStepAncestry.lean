import P196.Actual196NongrowthAdjacency.NineNineZeroSeventeenThreeStepAncestry

/-!
UNCOMPILED IMPORTED-TYPE AUDIT. The sole endpoint type is fully expanded.
All three earlier canonical rows, all three actual bounded transports,
the width identities, the final nongrowth edge, and both correlated
incoming branches are retained. No predicate alias abbreviates the claim.
-/
namespace P196.Actual196NongrowthAdjacency.NineNineZeroSeventeenThreeStepAncestryAudit

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.NineNineZeroSeventeenThreeStepAncestry.numeric_after_three_nine_nine_zero_seventeen :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n t) d L)
    (_hp : 4 ≤ L ∧ columnSum d L 0 = 9 ∧ columnSum d L 1 = 9 ∧
      columnSum d L 2 = 0 ∧ columnSum d L 3 = 17),
    ∃ (d0 d1 d2 : Nat → Nat) (V W X : Nat),
      Canonical (orbit n (t - 3)) d0 V ∧
      Canonical (orbit n (t - 2)) d1 W ∧
      Canonical (orbit n (t - 1)) d2 X ∧
      W = nextWidth (columnSum d0 V) V ∧
      (∀ i, i < W →
        columnSum d1 W i = nextColumns (columnSum d0 V) V i) ∧
      X = nextWidth (columnSum d1 W) W ∧
      (∀ i, i < X →
        columnSum d2 X i = nextColumns (columnSum d1 W) W i) ∧
      L = nextWidth (columnSum d2 X) X ∧
      (∀ i, i < L →
        columnSum d L i = nextColumns (columnSum d2 X) X i) ∧
      W = V + carry (columnSum d0 V) V ∧
      carry (columnSum d2 X) X = 0 ∧ L = X ∧ 8 ≤ X ∧
      columnSum d2 X 0 = 4 ∧ columnSum d2 X 1 = 9 ∧
      columnSum d2 X 2 = 10 ∧ columnSum d2 X 3 = 8 ∧
      carry (columnSum d2 X) (X - 2) = 1 ∧
      carry (columnSum d2 X) (X - 3) = 0 ∧
      carry (columnSum d2 X) (X - 4) = 0 ∧
      ((carry (columnSum d1 W) W = 0 ∧ X = W ∧ 9 ≤ W ∧
         columnSum d1 W 0 = 2 ∧ columnSum d1 W 1 = 4 ∧
         columnSum d1 W 2 = 15 ∧ columnSum d1 W 3 = 3 ∧
         carry (columnSum d1 W) (W - 1) = 0 ∧
         carry (columnSum d1 W) (W - 2) = 1 ∧
         carry (columnSum d1 W) (W - 3) = 0 ∧
         carry (columnSum d1 W) (W - 4) = 1) ∨
       (carry (columnSum d1 W) W = 1 ∧ X = W + 1 ∧ 7 ≤ W ∧
         columnSum d1 W 0 = 13 ∧
         ((columnSum d1 W 1 = 5 ∧ carry (columnSum d1 W) (W - 1) = 0) ∨
          (columnSum d1 W 1 = 14 ∧ carry (columnSum d1 W) (W - 1) = 1)) ∧
         ((columnSum d1 W 2 = 5 ∧ carry (columnSum d1 W) (W - 2) = 0) ∨
          (columnSum d1 W 2 = 14 ∧ carry (columnSum d1 W) (W - 2) = 1)) ∧
         ((columnSum d1 W 3 = 3 ∧ carry (columnSum d1 W) (W - 3) = 0) ∨
          (columnSum d1 W 3 = 12 ∧ carry (columnSum d1 W) (W - 3) = 1)))))
#print axioms P196.Actual196NongrowthAdjacency.NineNineZeroSeventeenThreeStepAncestry.numeric_after_three_nine_nine_zero_seventeen

end P196.Actual196NongrowthAdjacency.NineNineZeroSeventeenThreeStepAncestryAudit

import P196.Actual196NongrowthAdjacency.NineNineZeroSeventeenRefinedAncestry

-- Fully expanded intended type for the strengthened single endpoint.
-- UNCOMPILED; FourCases, WidthTen and SecondHighWidthTwelve remain pending CI.
-- Prior unrun source66801595/audit3d0c1ffc remain preserved.
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.NineNineZeroSeventeenRefinedAncestry.numeric_after_six_nine_nine_zero_seventeen_refined :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 6 ≤ t)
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
       (carry (columnSum d1 W) W = 1 ∧ X = W + 1 ∧ 10 ≤ W ∧
         columnSum d1 W 0 = 13 ∧
         ∃ a b c : Nat, a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
           columnSum d1 W 1 = 5 + 9 * a ∧
           columnSum d1 W 2 = 5 + 9 * b ∧
           columnSum d1 W 3 = 3 + 9 * c ∧
           carry (columnSum d1 W) (W - 1) = a ∧
           carry (columnSum d1 W) (W - 2) = b ∧
           carry (columnSum d1 W) (W - 3) = c ∧
           1 ≤ b + c ∧ (a = 1 → b = 1 ∧ c = 1) ∧
           (a = 0 ∧ b = 1 → 12 ≤ W))))

#print axioms P196.Actual196NongrowthAdjacency.NineNineZeroSeventeenRefinedAncestry.numeric_after_six_nine_nine_zero_seventeen_refined

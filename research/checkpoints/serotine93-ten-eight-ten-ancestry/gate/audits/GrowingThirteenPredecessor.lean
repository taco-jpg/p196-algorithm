import P196.Actual196NongrowthAdjacency.GrowingThirteenPredecessor

/-!
UNCOMPILED FULL INTENDED-TYPE AUDIT. No native acceptance is claimed.
Source blob 9cfefa2df26ae1d80dd786c38b9e2b2b27e69a1d; 12799B; SHA25647591567b354a9242b4cfa896de0f6504abaea2d43c7812b92ce1d1856a6879d.
Both complete public types are stated without a profile abbreviation.
The raw inverse derives its width bounds, all four coefficients,
all eight physical carries 和 both width7/8 center conditions.
The numeric endpoint retains actual t-3→t-2, t≥3, canonical rows,
exact width equality 和 every in-width successor column.
-/

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.GrowingThirteenPredecessor.four_column_inverse :
  ∀ (q : Nat → Nat) (L a b c : Nat) (_hq : Admissible L q)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_h0 : nextColumns q L 0 = 13)
    (_h1 : nextColumns q L 1 = 5 + 9 * a)
    (_h2 : nextColumns q L 2 = 5 + 9 * b)
    (_h3 : nextColumns q L 3 = 3 + 9 * c),
    7 ≤ L ∧ carry q L = 0 ∧ nextWidth q L = L ∧
      q 0 = 6 ∧ q 1 = 12 + 5 * a ∧ q 2 + 10 * a = 12 + 4 * b ∧
      q 3 = 1 + 10 * b + (4 + a) * c ∧
      carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 + a = 1 ∧ carry q 4 = b ∧
      carry q (L - 1) = 1 ∧ carry q (L - 2) + a = 1 ∧
      carry q (L - 3) = b ∧ carry q (L - 4) = (a + c) % 2 ∧
      (L = 7 → a = 1 ∧ c = 1) ∧ (L = 8 → b = (a + c) % 2))
#print axioms P196.Actual196NongrowthAdjacency.GrowingThirteenPredecessor.four_column_inverse

#check (P196.Actual196NongrowthAdjacency.GrowingThirteenPredecessor.numeric_after_three_growing_thirteen_predecessor :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 3 ≤ t)
    (p : Nat → Nat) (W a b c : Nat)
    (_hp : Canonical (orbit n (t - 2)) p W)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_h0 : columnSum p W 0 = 13)
    (_h1 : columnSum p W 1 = 5 + 9 * a)
    (_h2 : columnSum p W 2 = 5 + 9 * b)
    (_h3 : columnSum p W 3 = 3 + 9 * c),
    ∃ (d : Nat → Nat) (L : Nat),
      Canonical (orbit n (t - 3)) d L ∧
      W = nextWidth (columnSum d L) L ∧
      (∀ i, i < W →
        columnSum p W i = nextColumns (columnSum d L) L i) ∧
      L = W ∧
      7 ≤ L ∧
      carry (columnSum d L) L = 0 ∧
      nextWidth (columnSum d L) L = L ∧
      columnSum d L 0 = 6 ∧
      columnSum d L 1 = 12 + 5 * a ∧
      columnSum d L 2 + 10 * a = 12 + 4 * b ∧
      columnSum d L 3 = 1 + 10 * b + (4 + a) * c ∧
      carry (columnSum d L) 1 = 0 ∧
      carry (columnSum d L) 2 = 1 ∧
      carry (columnSum d L) 3 + a = 1 ∧
      carry (columnSum d L) 4 = b ∧
      carry (columnSum d L) (L - 1) = 1 ∧
      carry (columnSum d L) (L - 2) + a = 1 ∧
      carry (columnSum d L) (L - 3) = b ∧
      carry (columnSum d L) (L - 4) = (a + c) % 2 ∧
      (L = 7 → a = 1 ∧ c = 1) ∧
      (L = 8 → b = (a + c) % 2))

#print axioms P196.Actual196NongrowthAdjacency.GrowingThirteenPredecessor.numeric_after_three_growing_thirteen_predecessor

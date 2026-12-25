import P196.Direct196Nongrowth.Prefix10618Ancestry

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat) (L : Nat), Admissible L q →
    (4 ≤ nextWidth q L ∧ nextColumns q L 0 = 10 ∧
      nextColumns q L 1 = 6 ∧ nextColumns q L 2 = 18 ∧
      nextColumns q L 3 ≤ 17) →
    carry q L = 0 ∧ (4 ≤ L ∧ q 0 = 5 ∧ q 1 = 3 ∧ q 2 = 9 ∧ q 3 ≤ 8) :=
  P196.Direct196Nongrowth.Prefix10618Ancestry.prefix_10618_le_seventeen_inverse

example : ∀ (q : Nat → Nat) (L : Nat), Admissible L q →
    (4 ≤ nextWidth q L ∧ nextColumns q L 0 = 5 ∧
      nextColumns q L 1 = 3 ∧ nextColumns q L 2 = 9 ∧
      nextColumns q L 3 ≤ 8) →
    carry q L = 0 ∧ (4 ≤ L ∧ q 0 = 2 ∧ q 1 = 11 ∧ q 2 = 14 ∧ q 3 ≤ 3) :=
  P196.Direct196Nongrowth.Prefix10618Ancestry.prefix_539_le_eight_inverse

example : ∀ (q : Nat → Nat) (L : Nat), Admissible L q →
    (4 ≤ nextWidth q L ∧ nextColumns q L 0 = 2 ∧
      nextColumns q L 1 = 11 ∧ nextColumns q L 2 = 14 ∧
      nextColumns q L 3 ≤ 3) →
    carry q L = 0 ∧ (3 ≤ L ∧ q 0 = 1 ∧ q 1 = 5 ∧ q 2 = 17) :=
  P196.Direct196Nongrowth.Prefix10618Ancestry.prefix_21114_le_three_inverse

example : ∀ (n : Nat), 0 < n → ∀ (d : Nat → Nat) (L : Nat),
    Canonical (orbit n 4) d L →
    ¬ (4 ≤ L ∧ columnSum d L 0 = 10 ∧ columnSum d L 1 = 6 ∧
      columnSum d L 2 = 18 ∧ columnSum d L 3 ≤ 17) :=
  P196.Direct196Nongrowth.Prefix10618Ancestry.numeric_four_step_no_small_fourth

example : ∀ (n t : Nat), 0 < n → 4 ≤ t → ∀ (d : Nat → Nat) (L : Nat),
    Canonical (orbit n t) d L →
    ¬ (4 ≤ L ∧ columnSum d L 0 = 10 ∧ columnSum d L 1 = 6 ∧
      columnSum d L 2 = 18 ∧ columnSum d L 3 ≤ 17) :=
  P196.Direct196Nongrowth.Prefix10618Ancestry.numeric_after_four_no_small_fourth

example : ∀ (n t : Nat), 0 < n → 4 ≤ t → ∀ (d : Nat → Nat) (L : Nat),
    Canonical (orbit n t) d L → 4 ≤ L →
    columnSum d L 0 = 10 → columnSum d L 1 = 6 →
    columnSum d L 2 = 18 → columnSum d L 3 = 18 :=
  P196.Direct196Nongrowth.Prefix10618Ancestry.numeric_after_four

#print axioms P196.Direct196Nongrowth.Prefix10618Ancestry.prefix_10618_le_seventeen_inverse
#print axioms P196.Direct196Nongrowth.Prefix10618Ancestry.prefix_539_le_eight_inverse
#print axioms P196.Direct196Nongrowth.Prefix10618Ancestry.prefix_21114_le_three_inverse
#print axioms P196.Direct196Nongrowth.Prefix10618Ancestry.numeric_four_step_no_small_fourth
#print axioms P196.Direct196Nongrowth.Prefix10618Ancestry.numeric_after_four_no_small_fourth
#print axioms P196.Direct196Nongrowth.Prefix10618Ancestry.numeric_after_four

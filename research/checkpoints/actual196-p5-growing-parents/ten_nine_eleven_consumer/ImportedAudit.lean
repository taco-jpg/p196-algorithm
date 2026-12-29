import TenNineElevenPrefixExclusion

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.TenNineElevenPrefixExclusion

set_option autoImplicit false
set_option Elab.async false

-- Complete imported supplied-row contract, with both Prefix predicates expanded.
example : ∀ (n t : Nat), 0 < n → 1 ≤ t →
    ∀ (m l : Nat → Nat) (M L : Nat),
    Canonical (orbit n (t - 1)) m M → Canonical (orbit n t) l L →
    (3 ≤ L ∧ columnSum l L 0 = 10 ∧ columnSum l L 1 = 9 ∧ columnSum l L 2 = 11) →
    4 ≤ L ∧ 4 ≤ M ∧ carry (columnSum m M) M = 0 ∧ M = L ∧
      nextWidth (columnSum m M) M = L ∧
      (∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i) ∧
      (3 ≤ M ∧ columnSum m M 0 = 5 ∧ columnSum m M 1 = 4 ∧ columnSum m M 2 = 15) ∧
      carry (columnSum m M) 1 = 0 ∧ carry (columnSum m M) 2 = 0 ∧
      carry (columnSum m M) 3 = 1 ∧
      backCarry (columnSum m M) M 1 = 0 ∧
      backCarry (columnSum m M) M 2 = 1 ∧
      backCarry (columnSum m M) M 3 = 1 :=
  @canonical_ten_nine_eleven_parents

example : ∀ (n t : Nat), 0 < n → 6 ≤ t →
    ∀ (l : Nat → Nat) (L : Nat), Canonical (orbit n t) l L →
    ¬ (3 ≤ L ∧ columnSum l L 0 = 10 ∧ columnSum l L 1 = 9 ∧
      columnSum l L 2 = 11) :=
  @numeric_after_six_no_ten_nine_eleven

example : ∀ (t : Nat) (l : Nat → Nat) (L : Nat),
    Canonical (orbit 196 t) l L →
    ¬ (3 ≤ L ∧ columnSum l L 0 = 10 ∧ columnSum l L 1 = 9 ∧
      columnSum l L 2 = 11) :=
  @decimal196_all_time_no_ten_nine_eleven

#print axioms canonical_ten_nine_eleven_parents
#print axioms numeric_after_six_no_ten_nine_eleven
#print axioms decimal196_all_time_no_ten_nine_eleven

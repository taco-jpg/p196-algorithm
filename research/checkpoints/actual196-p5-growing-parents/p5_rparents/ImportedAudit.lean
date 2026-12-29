import P196.Direct196Nongrowth.SevenFourTwelveRParents
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
open P196.Direct196Nongrowth.SevenFourTwelveRParents
set_option autoImplicit false
set_option Elab.async false

-- Fully expanded raw contract covers both incoming modes and all short widths.
example : ∀ (s : Nat → Nat) (N : Nat), Admissible N s →
    (3≤nextWidth s N ∧ nextColumns s N 0=7 ∧
      nextColumns s N 1=4 ∧ nextColumns s N 2=12) →
    4≤N ∧ (carry s N=0 ∧ s 0=3 ∧ s 1=12 ∧ s 2=5 ∧
    carry s 0=0 ∧ carry s 1=0 ∧ carry s 2=1 ∧ carry s 3=0 ∧
    backCarry s N 0=0 ∧ backCarry s N 1=1 ∧
    backCarry s N 2=0 ∧ backCarry s N 3=1) :=
  @raw_seven_four_twelve_source_profile

-- SAME supplied rows, original age, exact width equality, full map and ports.
example : ∀ (n t : Nat), 1≤t → ∀ (s r : Nat → Nat) (N L : Nat),
    Canonical (orbit n (t-1)) s N → Canonical (orbit n t) r L →
    3≤L →
    (columnSum r L 0=7 ∧ columnSum r L 1=4 ∧ columnSum r L 2=12) →
    5≤L ∧ N=L ∧ nextWidth (columnSum s N) N=L ∧
    (∀ i, i<L → nextColumns (columnSum s N) N i=columnSum r L i) ∧
    (carry (columnSum s N) N=0 ∧ (columnSum s N) 0=3 ∧ (columnSum s N) 1=12 ∧ (columnSum s N) 2=5 ∧
    carry (columnSum s N) 0=0 ∧ carry (columnSum s N) 1=0 ∧ carry (columnSum s N) 2=1 ∧ carry (columnSum s N) 3=0 ∧
    backCarry (columnSum s N) N 0=0 ∧ backCarry (columnSum s N) N 1=1 ∧
    backCarry (columnSum s N) N 2=0 ∧ backCarry (columnSum s N) N 3=1) :=
  @canonical_seven_four_twelve_s_parents

#print axioms SourceProfile
#print axioms raw_seven_four_twelve_source_profile
#print axioms canonical_seven_four_twelve_s_parents

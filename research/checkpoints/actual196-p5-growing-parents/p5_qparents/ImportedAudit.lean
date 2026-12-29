import P196.Direct196Nongrowth.FourteenNineFiveQParents

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
open P196.Direct196Nongrowth.FourteenNineFiveQParents
set_option autoImplicit false
set_option Elab.async false

-- Full imported types, including expanded mode/tail/profile predicates.
example : ∀ (r : Nat → Nat) (N a b : Nat),
    Admissible N r → 5≤N →
    ((a=4 ∧ (b=9 ∨ b=18)) ∨ (a=13 ∧ b=18)) →
    (nextColumns r N 0=14 ∧ nextColumns r N 1=9 ∧
      nextColumns r N 2=5 ∧ nextColumns r N 3=a ∧ nextColumns r N 4=b) →
    carry r N=0 ∧ r 0=7 ∧ r 1=4 ∧ r 2=12 ∧
    carry r 1=0 ∧ carry r 2=0 ∧ carry r 3=1 ∧
    backCarry r N 1=0 ∧ backCarry r N 2=1 ∧ backCarry r N 3=1 ∧
    ((a=4 ∧ b=9 ∧ r 3=11 ∧ r 4=14 ∧ carry r 4=1 ∧ carry r 5=1 ∧
        backCarry r N 4=1 ∧ backCarry r N 5=0) ∨
     (a=4 ∧ b=18 ∧ r 3=11 ∧ r 4=18 ∧ carry r 4=1 ∧ carry r 5=1 ∧
        backCarry r N 4=1 ∧ backCarry r N 5=1) ∨
     (a=13 ∧ b=18 ∧ r 3=16 ∧ r 4=8 ∧ carry r 4=1 ∧ carry r 5=0 ∧
        backCarry r N 4=0 ∧ backCarry r N 5=1)) :=
  @raw_fourteen_nine_five_r_profile

example : ∀ (n t : Nat), 1≤t → ∀ (r q : Nat → Nat) (N L a b : Nat),
    Canonical (orbit n (t-1)) r N → Canonical (orbit n t) q L →
    5≤L → ((a=4 ∧ (b=9 ∨ b=18)) ∨ (a=13 ∧ b=18)) →
    (columnSum q L 0=14 ∧ columnSum q L 1=9 ∧
      columnSum q L 2=5 ∧ columnSum q L 3=a ∧ columnSum q L 4=b) →
    9≤L ∧ N=L ∧ nextWidth (columnSum r N) N=L ∧
    (∀ i, i<L → nextColumns (columnSum r N) N i=columnSum q L i) ∧
    carry (columnSum r N) N=0 ∧ (columnSum r N) 0=7 ∧ (columnSum r N) 1=4 ∧ (columnSum r N) 2=12 ∧
    carry (columnSum r N) 1=0 ∧ carry (columnSum r N) 2=0 ∧ carry (columnSum r N) 3=1 ∧
    backCarry (columnSum r N) N 1=0 ∧ backCarry (columnSum r N) N 2=1 ∧ backCarry (columnSum r N) N 3=1 ∧
    ((a=4 ∧ b=9 ∧ (columnSum r N) 3=11 ∧ (columnSum r N) 4=14 ∧ carry (columnSum r N) 4=1 ∧ carry (columnSum r N) 5=1 ∧
        backCarry (columnSum r N) N 4=1 ∧ backCarry (columnSum r N) N 5=0) ∨
     (a=4 ∧ b=18 ∧ (columnSum r N) 3=11 ∧ (columnSum r N) 4=18 ∧ carry (columnSum r N) 4=1 ∧ carry (columnSum r N) 5=1 ∧
        backCarry (columnSum r N) N 4=1 ∧ backCarry (columnSum r N) N 5=1) ∨
     (a=13 ∧ b=18 ∧ (columnSum r N) 3=16 ∧ (columnSum r N) 4=8 ∧ carry (columnSum r N) 4=1 ∧ carry (columnSum r N) 5=0 ∧
        backCarry (columnSum r N) N 4=0 ∧ backCarry (columnSum r N) N 5=1)) :=
  @canonical_fourteen_nine_five_r_parents

#print axioms TailCase
#print axioms NongrowingProfile
#print axioms raw_fourteen_nine_five_r_profile
#print axioms canonical_fourteen_nine_five_r_parents

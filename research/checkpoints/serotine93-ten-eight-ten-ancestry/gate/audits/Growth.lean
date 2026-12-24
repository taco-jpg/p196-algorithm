import P196.Actual196NongrowthAdjacency.TenEightTenGrowth

namespace P196.Actual196NongrowthAdjacency.ArchivalAudit
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open CarryHistory DecimalPrefixObstruction
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.TenEightTenGrowth.growth_inverse :
  ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q) (_hg : carry q L = 1)
    (_hp : Prefix (nextColumns q L) (nextWidth q L) 10 8 10),
    5 ≤ L ∧ q 0 = 9 ∧ q 1 = 18 ∧ (q 2 = 1 ∨ q 2 = 10))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenGrowth.growth_inverse

#check (P196.Actual196NongrowthAdjacency.TenEightTenGrowth.previous_growth :
  ∀ (r : Nat → Nat) (L : Nat)
    (_ha : Admissible L r)
    (_hg : carry (nextColumns r L) (nextWidth r L) = 1)
    (_hp : Prefix
      (nextColumns (nextColumns r L) (nextWidth r L))
      (nextWidth (nextColumns r L) (nextWidth r L)) 10 8 10),
    5 ≤ L ∧ carry r L = 1 ∧ r 0 = 18 ∧ r 1 = 18 ∧
      nextColumns r L 2 = 10 ∧ (r 2 = 1 ∨ r 2 = 10))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenGrowth.previous_growth

#check (P196.Actual196NongrowthAdjacency.TenEightTenGrowth.canonical_two_step_growth :
  ∀ (n : Nat) (d0 d1 d2 : Nat → Nat) (L0 L1 L2 : Nat)
    (_h0 : Canonical n d0 L0)
    (_h1 : Canonical (step n) d1 L1)
    (_h2 : Canonical (step (step n)) d2 L2)
    (_hg : carry (columnSum d1 L1) L1 = 1)
    (_hp : Prefix (columnSum d2 L2) L2 10 8 10),
    5 ≤ L0 ∧ carry (columnSum d0 L0) L0 = 1 ∧
      columnSum d0 L0 0 = 18 ∧ columnSum d0 L0 1 = 18 ∧
      columnSum d1 L1 2 = 10 ∧
      (columnSum d0 L0 2 = 1 ∨ columnSum d0 L0 2 = 10))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenGrowth.canonical_two_step_growth

#check (P196.Actual196NongrowthAdjacency.TenEightTenGrowth.numeric_after_four_two_growth :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 4 ≤ t)
    (d2 d1 d : Nat → Nat) (L2 L1 L : Nat)
    (_h2 : Canonical (orbit n (t-2)) d2 L2)
    (_h1 : Canonical (orbit n (t-1)) d1 L1)
    (_h : Canonical (orbit n t) d L)
    (_hp : Prefix (columnSum d L) L 10 8 10),
    carry (columnSum d1 L1) L1 = 1 ∧
      5 ≤ L2 ∧ carry (columnSum d2 L2) L2 = 1 ∧
      columnSum d2 L2 0 = 18 ∧ columnSum d2 L2 1 = 18 ∧
      columnSum d1 L1 2 = 10 ∧
      (columnSum d2 L2 2 = 1 ∨ columnSum d2 L2 2 = 10))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenGrowth.numeric_after_four_two_growth

#check (P196.Actual196NongrowthAdjacency.TenEightTenGrowth.actual196_after_four_two_growth :
  ∀ (t : Nat) (_ht : 4 ≤ t)
    (d2 d1 d : Nat → Nat) (L2 L1 L : Nat)
    (_h2 : Canonical (orbit 196 (t-2)) d2 L2)
    (_h1 : Canonical (orbit 196 (t-1)) d1 L1)
    (_h : Canonical (orbit 196 t) d L)
    (_hp : Prefix (columnSum d L) L 10 8 10),
    carry (columnSum d1 L1) L1 = 1 ∧
      5 ≤ L2 ∧ carry (columnSum d2 L2) L2 = 1 ∧
      columnSum d2 L2 0 = 18 ∧ columnSum d2 L2 1 = 18 ∧
      columnSum d1 L1 2 = 10 ∧
      (columnSum d2 L2 2 = 1 ∨ columnSum d2 L2 2 = 10))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenGrowth.actual196_after_four_two_growth

end P196.Actual196NongrowthAdjacency.ArchivalAudit

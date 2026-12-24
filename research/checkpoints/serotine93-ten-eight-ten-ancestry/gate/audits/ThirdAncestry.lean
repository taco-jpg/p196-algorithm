import P196.Actual196NongrowthAdjacency.TenEightTenThirdAncestry

namespace P196.Actual196NongrowthAdjacency.ArchivalAudit

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.TenEightTenThirdAncestry.third_inverse :
  ∀ (s : Nat → Nat) (L : Nat)
    (_ha : Admissible L s)
    (_hwidth : 3 ≤ nextWidth s L)
    (_hhead : nextColumns s L 0 = 18)
    (_hsecond : nextColumns s L 1 = 18)
    (_hthird : nextColumns s L 2 = 1 ∨ nextColumns s L 2 = 10),
    carry s L = 0 ∧ s 0 = 9 ∧ s 1 = 9 ∧ carry s (L - 2) = 0 ∧
      ((7 ≤ L ∧ nextColumns s L 2 = 1 ∧
          s 2 = 0 ∧ carry s (L - 3) = 1) ∨
       (6 ≤ L ∧ nextColumns s L 2 = 10 ∧
          s 2 = 5 ∧ carry s (L - 3) = 0)))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenThirdAncestry.third_inverse

#check (P196.Actual196NongrowthAdjacency.TenEightTenThirdAncestry.three_step_ancestry :
  ∀ (s : Nat → Nat) (L : Nat)
    (_ha : Admissible L s)
    (_hg : carry
      (nextColumns (nextColumns s L) (nextWidth s L))
      (nextWidth (nextColumns s L) (nextWidth s L)) = 1)
    (_hp : Prefix
      (nextColumns
        (nextColumns (nextColumns s L) (nextWidth s L))
        (nextWidth (nextColumns s L) (nextWidth s L)))
      (nextWidth
        (nextColumns (nextColumns s L) (nextWidth s L))
        (nextWidth (nextColumns s L) (nextWidth s L))) 10 8 10),
    carry s L = 0 ∧
      carry (nextColumns s L) (nextWidth s L) = 1 ∧
      carry (nextColumns (nextColumns s L) (nextWidth s L))
        (nextWidth (nextColumns s L) (nextWidth s L)) = 1 ∧
      s 0 = 9 ∧ s 1 = 9 ∧ carry s (L - 2) = 0 ∧
      ((7 ≤ L ∧ nextColumns s L 2 = 1 ∧
          s 2 = 0 ∧ carry s (L - 3) = 1) ∨
       (6 ≤ L ∧ nextColumns s L 2 = 10 ∧
          s 2 = 5 ∧ carry s (L - 3) = 0)))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenThirdAncestry.three_step_ancestry

#check (P196.Actual196NongrowthAdjacency.TenEightTenThirdAncestry.canonical_three_step_ancestry :
  ∀ (n : Nat) (d0 d1 d2 d3 : Nat → Nat) (L0 L1 L2 L3 : Nat)
    (_h0 : Canonical n d0 L0)
    (_h1 : Canonical (step n) d1 L1)
    (_h2 : Canonical (step (step n)) d2 L2)
    (_h3 : Canonical (step (step (step n))) d3 L3)
    (_hg : carry (columnSum d2 L2) L2 = 1)
    (_hp : Prefix (columnSum d3 L3) L3 10 8 10),
    L1 = L0 ∧ L2 = L0 + 1 ∧ L3 = L0 + 2 ∧
      carry (columnSum d0 L0) L0 = 0 ∧
      carry (columnSum d1 L1) L1 = 1 ∧
      carry (columnSum d2 L2) L2 = 1 ∧
      columnSum d0 L0 0 = 9 ∧ columnSum d0 L0 1 = 9 ∧
      carry (columnSum d0 L0) (L0 - 2) = 0 ∧
      ((7 ≤ L0 ∧ columnSum d1 L1 2 = 1 ∧
          columnSum d0 L0 2 = 0 ∧ carry (columnSum d0 L0) (L0 - 3) = 1) ∨
       (6 ≤ L0 ∧ columnSum d1 L1 2 = 10 ∧
          columnSum d0 L0 2 = 5 ∧ carry (columnSum d0 L0) (L0 - 3) = 0)))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenThirdAncestry.canonical_three_step_ancestry

#check (P196.Actual196NongrowthAdjacency.TenEightTenThirdAncestry.numeric_after_four_three_step :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 4 ≤ t)
    (d3 d2 d1 d : Nat → Nat) (L3 L2 L1 L : Nat)
    (_h3 : Canonical (orbit n (t - 3)) d3 L3)
    (_h2 : Canonical (orbit n (t - 2)) d2 L2)
    (_h1 : Canonical (orbit n (t - 1)) d1 L1)
    (_h : Canonical (orbit n t) d L)
    (_hp : Prefix (columnSum d L) L 10 8 10),
    L2 = L3 ∧ L1 = L3 + 1 ∧ L = L3 + 2 ∧
      carry (columnSum d3 L3) L3 = 0 ∧
      carry (columnSum d2 L2) L2 = 1 ∧
      carry (columnSum d1 L1) L1 = 1 ∧
      columnSum d3 L3 0 = 9 ∧ columnSum d3 L3 1 = 9 ∧
      carry (columnSum d3 L3) (L3 - 2) = 0 ∧
      ((7 ≤ L3 ∧ columnSum d2 L2 2 = 1 ∧
          columnSum d3 L3 2 = 0 ∧ carry (columnSum d3 L3) (L3 - 3) = 1) ∨
       (6 ≤ L3 ∧ columnSum d2 L2 2 = 10 ∧
          columnSum d3 L3 2 = 5 ∧ carry (columnSum d3 L3) (L3 - 3) = 0)))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenThirdAncestry.numeric_after_four_three_step

#check (P196.Actual196NongrowthAdjacency.TenEightTenThirdAncestry.actual196_after_four_three_step :
  ∀ (t : Nat) (_ht : 4 ≤ t)
    (d3 d2 d1 d : Nat → Nat) (L3 L2 L1 L : Nat)
    (_h3 : Canonical (orbit 196 (t - 3)) d3 L3)
    (_h2 : Canonical (orbit 196 (t - 2)) d2 L2)
    (_h1 : Canonical (orbit 196 (t - 1)) d1 L1)
    (_h : Canonical (orbit 196 t) d L)
    (_hp : Prefix (columnSum d L) L 10 8 10),
    L2 = L3 ∧ L1 = L3 + 1 ∧ L = L3 + 2 ∧
      carry (columnSum d3 L3) L3 = 0 ∧
      carry (columnSum d2 L2) L2 = 1 ∧
      carry (columnSum d1 L1) L1 = 1 ∧
      columnSum d3 L3 0 = 9 ∧ columnSum d3 L3 1 = 9 ∧
      carry (columnSum d3 L3) (L3 - 2) = 0 ∧
      ((7 ≤ L3 ∧ columnSum d2 L2 2 = 1 ∧
          columnSum d3 L3 2 = 0 ∧ carry (columnSum d3 L3) (L3 - 3) = 1) ∨
       (6 ≤ L3 ∧ columnSum d2 L2 2 = 10 ∧
          columnSum d3 L3 2 = 5 ∧ carry (columnSum d3 L3) (L3 - 3) = 0)))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenThirdAncestry.actual196_after_four_three_step

end P196.Actual196NongrowthAdjacency.ArchivalAudit

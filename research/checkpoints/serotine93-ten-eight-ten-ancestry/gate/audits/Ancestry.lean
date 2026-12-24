import P196.Actual196NongrowthAdjacency.TenEightTenAncestry

namespace P196.Actual196NongrowthAdjacency.ArchivalAudit
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open CarryHistory DecimalPrefixObstruction
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.TenEightTenAncestry.ten_eight_ten_nongrowth_inverse :
  ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q)
    (_hg : carry q L = 0)
    (_hp : Prefix (nextColumns q L) (nextWidth q L) 10 8 10),
    Prefix q L 5 4 5)
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenAncestry.ten_eight_ten_nongrowth_inverse

#check (P196.Actual196NongrowthAdjacency.TenEightTenAncestry.five_four_five_inverse :
  ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q)
    (_hp : Prefix (nextColumns q L) (nextWidth q L) 5 4 5),
    carry q L = 0 ∧ Prefix q L 2 12 2)
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenAncestry.five_four_five_inverse

#check (P196.Actual196NongrowthAdjacency.TenEightTenAncestry.two_twelve_two_inverse :
  ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q)
    (_hp : Prefix (nextColumns q L) (nextWidth q L) 2 12 2),
    carry q L = 0 ∧ Prefix q L 1 6 1)
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenAncestry.two_twelve_two_inverse

#check (P196.Actual196NongrowthAdjacency.TenEightTenAncestry.no_nongrowth_fourth_step :
  ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q)
    (_hg : carry (iterPairs q L 3).2 (iterPairs q L 3).1 = 0),
    ¬ Prefix (iterPairs q L 4).2 (iterPairs q L 4).1 10 8 10)
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenAncestry.no_nongrowth_fourth_step

#check (P196.Actual196NongrowthAdjacency.TenEightTenAncestry.numeric_fourth_step_nongrowth_no_prefix :
  ∀ (n : Nat) (_hn : 0 < n)
    (d3 d4 : Nat → Nat) (L3 L4 : Nat)
    (_hd3 : Canonical (orbit n 3) d3 L3)
    (_hd4 : Canonical (orbit n 4) d4 L4)
    (_hg : carry (columnSum d3 L3) L3 = 0),
    ¬ Prefix (columnSum d4 L4) L4 10 8 10)
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenAncestry.numeric_fourth_step_nongrowth_no_prefix

#check (P196.Actual196NongrowthAdjacency.TenEightTenAncestry.numeric_after_four_nongrowth_no_prefix :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 4 ≤ t)
    (dprev d : Nat → Nat) (Lprev L : Nat)
    (_hprev : Canonical (orbit n (t - 1)) dprev Lprev)
    (_hnow : Canonical (orbit n t) d L)
    (_hg : carry (columnSum dprev Lprev) Lprev = 0),
    ¬ Prefix (columnSum d L) L 10 8 10)
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenAncestry.numeric_after_four_nongrowth_no_prefix

#check (P196.Actual196NongrowthAdjacency.TenEightTenAncestry.actual196_after_four_nongrowth_no_prefix :
  ∀ (t : Nat) (_ht : 4 ≤ t)
    (dprev d : Nat → Nat) (Lprev L : Nat)
    (_hprev : Canonical (orbit 196 (t - 1)) dprev Lprev)
    (_hnow : Canonical (orbit 196 t) d L)
    (_hg : carry (columnSum dprev Lprev) Lprev = 0),
    ¬ Prefix (columnSum d L) L 10 8 10)
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenAncestry.actual196_after_four_nongrowth_no_prefix

end P196.Actual196NongrowthAdjacency.ArchivalAudit

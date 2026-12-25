import P196.Direct196Nongrowth.FourteenAncestorGrowthRefinement

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (W r : Nat) (hr : r ≤ 1)
    (ha : Admissible W q) (hg : carry q W = 1)
    (hp : (4 ≤ nextWidth q W ∧ nextColumns q W 0 = 9 ∧ nextColumns q W 1 = 16 ∧ nextColumns q W 2 = 11 ∧ nextColumns q W 3 = 3+9*r)) :
    (6 ≤ W ∧ q 0 = 18 ∧ carry q 1 = 1 ∧
  ((q 1 = 7 ∧ carry q 2 = 0 ∧ carry q (W-1) = 0) ∨
   (q 1 = 16 ∧ carry q 2 = 1 ∧ carry q (W-1) = 1)) ∧
  ((q 2 = 4 ∧ carry q 3 = 0 ∧ carry q (W-2) = 0) ∨
   (q 2 = 13 ∧ carry q 3 = 1 ∧ carry q (W-2) = 1)) ∧
  ((r = 0 ∧ q 2 = 13 ∧ carry q 3 = 1 ∧ carry q (W-2) = 1 ∧
      q 3 = 9 ∧ carry q 4 = 1 ∧ carry q (W-3) = 0 ∧ carry q (W-4) = 0) ∨
   (r = 1 ∧
      ((q 3 = 8 ∧ carry q 4 = 0 ∧ carry q (W-3) = 0) ∨
       (q 3 = 17 ∧ carry q 4 = 1 ∧ carry q (W-3) = 1))))) ∧ 9 ≤ nextColumns q W 4 + 2*r :=
  P196.Direct196Nongrowth.FourteenAncestorGrowthRefinement.output_growth_refinement q W r hr ha hg hp

example
    (n r : Nat) (f a : Nat → Nat) (W V : Nat) (hr : r ≤ 1)
    (hf : Canonical n f W) (ha : Canonical (step n) a V)
    (hg : carry (columnSum f W) W = 1)
    (hp : (4 ≤ V ∧ columnSum a V 0 = 9 ∧ columnSum a V 1 = 16 ∧ columnSum a V 2 = 11 ∧ columnSum a V 3 = 3+9*r)) :
    V = W+1 ∧ (6 ≤ W ∧ (columnSum f W) 0 = 18 ∧ carry (columnSum f W) 1 = 1 ∧
  (((columnSum f W) 1 = 7 ∧ carry (columnSum f W) 2 = 0 ∧ carry (columnSum f W) (W-1) = 0) ∨
   ((columnSum f W) 1 = 16 ∧ carry (columnSum f W) 2 = 1 ∧ carry (columnSum f W) (W-1) = 1)) ∧
  (((columnSum f W) 2 = 4 ∧ carry (columnSum f W) 3 = 0 ∧ carry (columnSum f W) (W-2) = 0) ∨
   ((columnSum f W) 2 = 13 ∧ carry (columnSum f W) 3 = 1 ∧ carry (columnSum f W) (W-2) = 1)) ∧
  ((r = 0 ∧ (columnSum f W) 2 = 13 ∧ carry (columnSum f W) 3 = 1 ∧ carry (columnSum f W) (W-2) = 1 ∧
      (columnSum f W) 3 = 9 ∧ carry (columnSum f W) 4 = 1 ∧ carry (columnSum f W) (W-3) = 0 ∧ carry (columnSum f W) (W-4) = 0) ∨
   (r = 1 ∧
      (((columnSum f W) 3 = 8 ∧ carry (columnSum f W) 4 = 0 ∧ carry (columnSum f W) (W-3) = 0) ∨
       ((columnSum f W) 3 = 17 ∧ carry (columnSum f W) 4 = 1 ∧ carry (columnSum f W) (W-3) = 1))))) ∧
      9 ≤ columnSum a V 4 + 2*r :=
  P196.Direct196Nongrowth.FourteenAncestorGrowthRefinement.canonical_growth_refinement n r f a W V hr hf ha hg hp

#print axioms P196.Direct196Nongrowth.FourteenAncestorGrowthRefinement.output_growth_refinement
#print axioms P196.Direct196Nongrowth.FourteenAncestorGrowthRefinement.canonical_growth_refinement

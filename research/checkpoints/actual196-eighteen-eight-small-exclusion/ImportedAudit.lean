import P196.Actual196NongrowthAdjacency.EighteenEightSmallExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (t L b : Nat) (d : Nat → Nat) (hb : b<2)
    (hcan : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 3=[18,8,3+9*b]) : False := by
  exact P196.Actual196NongrowthAdjacency.EighteenEightSmallExclusion.actual_eighteen_eight_small_impossible t L b d hb hcan hprefix

example
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 3=[5,3,15]) : False := by
  exact P196.Actual196NongrowthAdjacency.EighteenEightSmallExclusion.actual_five_three_fifteen_impossible t L d hcan hprefix

#print axioms P196.Actual196NongrowthAdjacency.EighteenEightSmallExclusion.actual_eighteen_eight_small_impossible
#print axioms P196.Actual196NongrowthAdjacency.EighteenEightSmallExclusion.actual_five_three_fifteen_impossible

import P5AllTime196Exclusion
import P196.Direct196Nongrowth.FirstThreePrefixExclusion

namespace P196.Direct196Nongrowth.P5AllTimePrefix196

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization DecimalZeroGap
open DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false

/-- No canonical decimal row in the literal196 orbit has the column-sum
prefix [5,4,15], at any age and with no restrictions on later columns. -/
theorem decimal196_all_time_no_five_four_fifteen
    (t : Nat) (p : Nat → Nat) (L : Nat)
    (hp : Canonical (orbit 196 t) p L) :
    ¬ Prefix (columnSum p L) L 5 4 15 := by
  by_cases ht : 5 ≤ t
  · exact FirstThreePrefixExclusion.decimal196_after_five_no_five_four_fifteen
      t ht p L hp
  · exact P5AllTime196Exclusion.early196_no_prefix_five_four_fifteen
      t (by omega) p L hp

#print axioms decimal196_all_time_no_five_four_fifteen

end P196.Direct196Nongrowth.P5AllTimePrefix196

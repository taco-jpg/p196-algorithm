import P196.Agent104P620Witness.FastRowsBase

/-!
SOURCE_ONLY_UNCOMPILED.
Exact first predecessor of the sixteen SAME-Q prefixes supplied by
NonfullBHighFifthFourteenSevenSourceHistory. This equality is not a finite
rank bound, an actual occurrence, or a resolution of the incomplete census.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenFirstInverse
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem original_ten_column_singleton
    (a b c : Nat)
    (ha : a=8 ∨ a=17)
    (hb : b=1 ∨ b=10)
    (hc : c=6 ∨ c=7 ∨ c=15 ∨ c=16) :
    fastLongPred 10 [10,12,18,11,17,17,14,a,b,c] =
      [[5,6,9,5,18,18,6,(if a=8 then 14 else 18),
        (if a=8 then 0 else 10)+(if b=1 then 0 else 4),
        (if b=1 then 0 else 10)+(c-(if a=8 then 0 else 1))/2]] := by
  rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    decide

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenFirstInverse.original_ten_column_singleton
end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenFirstInverse

import P196.Actual196BSecondNongrowingElevenAncestryCore

/-!
A ten-coefficient obstruction found by inspecting already saved root1 records.
Both predecessor modes fail before the suffix is read. The suffix is arbitrary;
no new inverse query or finite ancestry expansion is used.

The actual consumer retains one genuine predecessor, the same canonical row,
positive time, and width at least twelve. This is a local prefix exclusion,
not an exclusion of the whole root1 family. Strict compilation remains pending.
-/
namespace Actual196BSecondNongrowingRootOneDeadTen

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingElevenAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def deadTenPrefix : List Nat := [5,6,17,9,10,5,12,9,8,0]

/-- The nongrowing branch stops before reading an arbitrary suffix. -/
theorem noPred2_dead_ten_append (suffix : List Nat) :
    noPred2 (deadTenPrefix ++ suffix) 0 0 = [] := by
  rfl

/-- The growing branch also stops before reading an arbitrary suffix. -/
theorem ovPred2_dead_ten_append (suffix : List Nat) :
    ovPred2 (deadTenPrefix ++ suffix) = [] := by
  rfl

/-- Both predecessor modes are included, with no restriction on the suffix. -/
theorem pred2_dead_ten_append (suffix : List Nat) :
    pred2 (deadTenPrefix ++ suffix) = [] := by
  unfold pred2
  rw [noPred2_dead_ten_append, ovPred2_dead_ten_append]
  rfl

/-- Every eleventh coefficient is excluded on the same genuine canonical row. -/
theorem actual_dead_ten_extension_impossible
    (t L z : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 12 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11 = deadTenPrefix ++ [z]) :
    False := by
  obtain ⟨_e, _K, _he, _hLK, hmem⟩ :=
    actual_previous_eleven_columns t L d ht hL hd
  rw [hp, pred2_dead_ten_append] at hmem
  exact List.not_mem_nil hmem

#print axioms actual_dead_ten_extension_impossible

end Actual196BSecondNongrowingRootOneDeadTen

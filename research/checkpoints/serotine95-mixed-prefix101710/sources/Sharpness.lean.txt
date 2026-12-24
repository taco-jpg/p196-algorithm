import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

namespace P196.Actual196NongrowthAdjacency.MixedPrefix101710.Sharpness
open DecimalDigits FoldedDecimal Lychrel196 DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def digits : Nat → Nat
  | 0 => 5
  | 1 => 8
  | 2 => 5
  | 3 => 1
  | 4 => 5
  | 5 => 9
  | 6 => 5
  | _ => 0

theorem third_iterate : orbit 1735000 3 = 5951585 := by decide +kernel

theorem canonical_target : Canonical (orbit 1735000 3) digits 7 := by
  rw [third_iterate]
  refine ⟨by decide, ?_, by decide, by decide +kernel⟩
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem third_prefix : Prefix (columnSum digits 7) 7 10 17 10 := by
  constructor
  · decide
  constructor
  · decide
  constructor <;> decide

/-- The universal exclusion after four steps cannot start at three. -/
theorem cutoff_sharp :
    ∃ n d L, 0 < n ∧ Canonical (orbit n 3) d L ∧
      Prefix (columnSum d L) L 10 17 10 :=
  ⟨1735000, digits, 7, by decide, canonical_target, third_prefix⟩

#print axioms third_iterate
#print axioms canonical_target
#print axioms third_prefix
#print axioms cutoff_sharp
end P196.Actual196NongrowthAdjacency.MixedPrefix101710.Sharpness

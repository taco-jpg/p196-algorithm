import P5AfterFiveExclusion

namespace P196.Direct196Nongrowth.P5AllTime196Exclusion

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization DecimalZeroGap
open DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false

/-- The first five ages are excluded using the accepted all-time width bound.
No decimal orbit value is enumerated. The supplied canonical row is retained. -/
theorem early196_no_prefix_five_four_fifteen
    (t : Nat) (ht : t ≤ 4) (p : Nat → Nat) (L : Nat)
    (hp : Canonical (orbit 196 t) p L) :
    ¬ Prefix (columnSum p L) L 5 4 15 := by
  intro hPrefix
  obtain ⟨e, W, he, _, hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hWL : W = L :=
    (canonical_columns_agree (orbit 196 t) e p W L he hp).1
  have hLle : L ≤ 5 := by omega
  have ha := NormalizationBridge.canonical_admissible (orbit 196 t) p L hp
  have hLge : 5 ≤ L := prefix_width_ge_five (columnSum p L) L 5 4 15
    ha hPrefix (by decide) (by decide)
  have hL5 : L = 5 := by omega
  have hEven := ha.2.2.2.2 2 (by omega) (by omega)
  rw [hPrefix.2.2.2] at hEven
  omega

/-- Neither five-column P5-lane target occurs at any age of the literal196
orbit, for any supplied canonical decimal representation of that same row. -/
theorem decimal196_all_time_no_p5
    (t : Nat) (p : Nat → Nat) (L z : Nat)
    (hp : Canonical (orbit 196 t) p L) (hL : 5 ≤ L) (hz : z = 13 ∨ z = 14) :
    ¬ (columnSum p L 0 = 5 ∧ columnSum p L 1 = 4 ∧
      columnSum p L 2 = 15 ∧ columnSum p L 3 = 9 ∧ columnSum p L 4 = z) := by
  by_cases hLate : 5 ≤ t
  · exact P5AfterFiveExclusion.decimal196_after_five_no_p5 t hLate p L z hp hL hz
  · intro hWord
    exact early196_no_prefix_five_four_fifteen t (by omega) p L hp
      ⟨by omega, hWord.1, hWord.2.1, hWord.2.2.1⟩

#print axioms early196_no_prefix_five_four_fifteen
#print axioms decimal196_all_time_no_p5

end P196.Direct196Nongrowth.P5AllTime196Exclusion

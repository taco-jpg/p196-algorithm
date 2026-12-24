import P196.Actual196NongrowthAdjacency.MixedPrefix101710.Consumer

/-! The arbitrary positive-orbit theorem yields an all-time invariant for196.
The first four literal states merely discharge the finite initial boundary. -/
namespace P196.Actual196NongrowthAdjacency.MixedPrefix101710
open DecimalDigits FoldedDecimal Lychrel196 DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def earlyWidth (t : Nat) : Nat := if t < 2 then 3 else 4

def earlyDigits : Nat → Nat → Nat
  | 0, 0 => 6
  | 0, 1 => 9
  | 0, 2 => 1
  | 1, 0 => 7
  | 1, 1 => 8
  | 1, 2 => 8
  | 2, 0 => 5
  | 2, 1 => 7
  | 2, 2 => 6
  | 2, 3 => 1
  | 3, 0 => 6
  | 3, 1 => 3
  | 3, 2 => 4
  | 3, 3 => 7
  | _, _ => 0

theorem early_canonical (t : Nat) (ht : t < 4) :
    Canonical (orbit 196 t) (earlyDigits t) (earlyWidth t) := by
  have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨by decide, ?_, by decide, by decide +kernel⟩
    intro i hi
    change i < 3 at hi
    have h : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases h with rfl | rfl | rfl <;> decide
  · refine ⟨by decide, ?_, by decide, by decide +kernel⟩
    intro i hi
    change i < 3 at hi
    have h : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases h with rfl | rfl | rfl <;> decide
  · refine ⟨by decide, ?_, by decide, by decide +kernel⟩
    intro i hi
    change i < 4 at hi
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨by decide, ?_, by decide, by decide +kernel⟩
    intro i hi
    change i < 4 at hi
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide

theorem early_outer_not_ten (t : Nat) (ht : t < 4) :
    columnSum (earlyDigits t) (earlyWidth t) 0 ≠ 10 := by
  have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Unconditional forbidden-prefix invariant of the original196 orbit.
No first-hit, residue, preceding growth-clock, or large-time premise remains. -/
theorem actual196_no_prefix (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    ¬ Prefix (columnSum d L) L 10 17 10 := by
  by_cases ht : 4 ≤ t
  · exact actual196_after_four_no_prefix t ht d L hd
  · have hsmall : t < 4 := by omega
    have hcan := early_canonical t hsmall
    obtain ⟨_, hcols⟩ := canonical_columns_agree (orbit 196 t)
      (earlyDigits t) d (earlyWidth t) L hcan hd
    intro hp
    exact early_outer_not_ten t hsmall ((hcols 0 hcan.1).trans hp.2.1)

#print axioms early_canonical
#print axioms early_outer_not_ten
#print axioms actual196_no_prefix
end P196.Actual196NongrowthAdjacency.MixedPrefix101710

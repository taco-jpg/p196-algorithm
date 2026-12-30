import P196.Foundations.LychrelDigitSums

/-! A literal U18 control with eight genuine incoming generations, no earlier
palindrome, and the displayed actual196 modular and width conditions throughout.
It starts at1499875300, not at196, and makes no all-time P196 claim. -/
namespace P196.Direct196Nongrowth.Earlier100U18AncestryWitness
open Lychrel196 DecimalDigits
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def seed : Nat := 1499875300

def numbers (t : Nat) : Nat :=
  [1499875300,1535665241,2961330592,5911662284,10734323479,
   108166667180,189933328981,379756668962,649623326935,
   1189246653881,3072813083692,6036616266395,11973242432701,
   22696666670612,44304333340234,87508666680578].getD t 0

def widths (t : Nat) : Nat :=
  [10,10,10,10,11,12,12,12,12,13,13,13,14,14,14,14].getD t 0

def digits (t i : Nat) : Nat := numbers t / 10^i % 10

def expectedGrowth (t : Nat) : Nat :=
  if t = 3 ∨ t = 4 ∨ t = 8 ∨ t = 11 then 1 else 0

theorem orbit_table : ∀ t : Fin 16, orbit seed t.val = numbers t.val := by
  decide

private theorem canonical_data : ∀ t : Fin 16,
    0 < widths t.val ∧ 0 < digits t.val (widths t.val - 1) ∧
    value (digits t.val) (widths t.val) = numbers t.val := by
  decide

theorem canonical_rows : ∀ t : Fin 16,
    Canonical (orbit seed t.val) (digits t.val) (widths t.val) := by
  intro t
  obtain ⟨hW, hLead, hVal⟩ := canonical_data t
  rw [orbit_table t]
  refine ⟨hW, ?_, hLead, hVal⟩
  intro i _
  have hm := Nat.mod_lt (numbers t.val / 10^i) (by decide : 0 < 10)
  unfold digits
  omega

theorem exact_growth : ∀ t : Fin 15,
    carry (columnSum (digits t.val) (widths t.val)) (widths t.val) =
      expectedGrowth t.val := by
  decide

theorem exact_U_row :
    widths 8 = 12 ∧
    (∀ i : Fin (widths 8), columnSum (digits 8) (widths 8) i.val =
      [11,7,18,12,4,6,6,4,12,18,7,11].getD i.val 0) ∧
    columnSum (digits 11) (widths 11) 0 = 11 ∧
    columnSum (digits 11) (widths 11) 1 = 9 := by
  decide

theorem final_columns_small :
    ∀ i : Fin (widths 14), columnSum (digits 14) (widths 14) i.val ≤ 9 := by
  decide

theorem matches_actual_modular_phase_and_width_bounds : ∀ t : Fin 16,
    orbit seed t.val % 99 = orbit 196 (14 + t.val) % 99 ∧
    (14 + t.val) + 11 ≤ 4 * widths t.val ∧
    2 * widths t.val ≤ (14 + t.val) + 7 := by
  decide

theorem first_palindrome_at_fifteen :
    (∀ t : Nat, t < 15 → ¬ Palindrome (orbit seed t)) ∧
    Palindrome (orbit seed 15) := by
  exact ⟨noPalindromeFor_sound 15 seed (by decide), by decide⟩

/-- All sixteen rows belong to one original orbit. U occurs after eight actual
steps, its first later palindrome is seven steps away, and every earlier row is
nonpalindromic. The numerical phase conditions do not assert actual196 entry. -/
theorem ancestry_compatible_counterexample :
    ∃ (n : Nat) (d : Nat → Nat → Nat) (w : Nat → Nat),
      n = 1499875300 ∧
      n ≠ orbit 196 14 ∧
      orbit n 8 ≠ orbit 196 22 ∧
      (∀ t : Fin 16, Canonical (orbit n t.val) (d t.val) (w t.val)) ∧
      w 8 = 12 ∧
      (∀ i : Fin (w 8), columnSum (d 8) (w 8) i.val =
        [11,7,18,12,4,6,6,4,12,18,7,11].getD i.val 0) ∧
      columnSum (d 11) (w 11) 0 = 11 ∧
      columnSum (d 11) (w 11) 1 = 9 ∧
      (∀ t : Fin 15, carry (columnSum (d t.val) (w t.val)) (w t.val) =
        if t.val = 3 ∨ t.val = 4 ∨ t.val = 8 ∨ t.val = 11 then 1 else 0) ∧
      (∀ i : Fin (w 14), columnSum (d 14) (w 14) i.val ≤ 9) ∧
      (∀ t : Fin 16,
        orbit n t.val % 99 = orbit 196 (14 + t.val) % 99 ∧
        (14 + t.val) + 11 ≤ 4 * w t.val ∧
        2 * w t.val ≤ (14 + t.val) + 7) ∧
      (∀ t : Nat, t < 15 → ¬ Palindrome (orbit n t)) ∧
      Palindrome (orbit n 15) := by
  obtain ⟨hW, hU, hG0, hG1⟩ := exact_U_row
  exact ⟨seed, digits, widths, rfl, by decide, by decide, canonical_rows,
    hW, hU, hG0, hG1, exact_growth, final_columns_small,
    matches_actual_modular_phase_and_width_bounds,
    first_palindrome_at_fifteen.1, first_palindrome_at_fifteen.2⟩

#print axioms ancestry_compatible_counterexample
end P196.Direct196Nongrowth.Earlier100U18AncestryWitness

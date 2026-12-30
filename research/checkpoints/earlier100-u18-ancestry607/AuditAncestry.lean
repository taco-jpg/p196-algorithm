import P196.Direct196Nongrowth.Earlier100U18AncestryWitness
open Lychrel196 DecimalDigits
open P196.Direct196Nongrowth.Earlier100U18AncestryWitness

example : ∃ (n : Nat) (d : Nat → Nat → Nat) (w : Nat → Nat),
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
  Palindrome (orbit n 15) := ancestry_compatible_counterexample

#print axioms orbit_table
#print axioms canonical_rows
#print axioms exact_growth
#print axioms exact_U_row
#print axioms final_columns_small
#print axioms matches_actual_modular_phase_and_width_bounds
#print axioms first_palindrome_at_fifteen
#print axioms ancestry_compatible_counterexample

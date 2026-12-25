import P196.Direct196Overflow.AZeroSavedLoop
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroSavedLoop
set_option autoImplicit false
set_option Elab.async false

example : ∀ n : Nat, ∃ (s : Nat → Nat → State) (a : Nat → Nat → Nat),
    s 0 = initialSavedState ∧ s (2*n+9) = finalSavedState ∧
    (∀ j, j < (2*n+9) → ∀ r, r < 10 →
      Transition (s j r) (a j r) (s (j+1) r)) ∧
    (∀ j, j < (2*n+9) → ∀ r, r < 10 →
      emit (s j r) (a j r) (s (j+1) r).high = a j (r+1)) ∧
    (∀ j, j < (2*n+9) → a j 10 = 0 ∨ a j 10 = 11) ∧
    (∃ j, j < (2*n+9) ∧ 10 ≤ a j 3 ∧ 10 ≤ a j 5) ∧
    (∃ j, j < (2*n+9) ∧ 10 ≤ a j 7) :=
  @Direct196Overflow.AZeroSavedLoop.padded_original_binary_columns

example : ¬ ∃ B : Nat, ∀ N : Nat,
    (∃ (s : Nat → Nat → State) (a : Nat → Nat → Nat),
    s 0 = initialSavedState ∧ s (N) = finalSavedState ∧
    (∀ j, j < (N) → ∀ r, r < 10 →
      Transition (s j r) (a j r) (s (j+1) r)) ∧
    (∀ j, j < (N) → ∀ r, r < 10 →
      emit (s j r) (a j r) (s (j+1) r).high = a j (r+1)) ∧
    (∀ j, j < (N) → a j 10 = 0 ∨ a j 10 = 11) ∧
    (∃ j, j < (N) ∧ 10 ≤ a j 3 ∧ 10 ≤ a j 5) ∧
    (∃ j, j < (N) ∧ 10 ≤ a j 7)) → N ≤ B :=
  @Direct196Overflow.AZeroSavedLoop.no_uniform_local_horizon

#print axioms Direct196Overflow.AZeroSavedLoop.padded_original_binary_columns
#print axioms Direct196Overflow.AZeroSavedLoop.no_uniform_local_horizon

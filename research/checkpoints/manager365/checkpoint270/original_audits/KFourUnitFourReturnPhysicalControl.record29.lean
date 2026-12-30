import P196.Direct196Nongrowth.KFourUnitFourReturnPhysicalControl

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap DecimalMass
open Direct196Nongrowth.KFourUnitFourReturnPhysicalControl
set_option autoImplicit false
set_option Elab.async false


example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ q, q < 10 → Canonical (N q) (d q) (W q) := by
  exact h.canonical

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.canonical
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.canonical

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ q, q < 9 → step (N q) = N (q + 1) := by
  exact h.exact_steps

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.exact_steps
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.exact_steps

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : W 0 = 50 ∧ W 1 = 50 ∧ W 2 = 50 ∧
    W 3 = 51 ∧ W 4 = 51 ∧
    W 5 = 52 ∧ W 6 = 52 ∧ W 7 = 52 ∧ W 8 = 52 ∧ W 9 = 52 := by
  exact h.row_widths

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.row_widths
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.row_widths

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ q, q < 9 → ∀ i, i < W (q + 1) →
    extended (columnSum (d q) (W q)) (W q) i = d (q + 1) i := by
  exact h.digit_joins

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.digit_joins
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.digit_joins

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ q, q < 9 → ∀ i, i < W (q + 1) →
    nextColumns (columnSum (d q) (W q)) (W q) i =
      columnSum (d (q + 1)) (W (q + 1)) i := by
  exact h.column_joins

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.column_joins
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.column_joins

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ q, q < 9 →
    nextWidth (columnSum (d q) (W q)) (W q) = W (q + 1) := by
  exact h.exact_next_widths

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.exact_next_widths
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.exact_next_widths

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ q, q < 9 →
    carry (columnSum (d q) (W q)) (W q) =
      (if q = 2 ∨ q = 4 then 1 else 0) := by
  exact h.carry_modes

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.carry_modes
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.carry_modes

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ q, q ≤ 8 → ¬ Palindrome (orbit (N 0) q) := by
  exact h.no_early_palindrome

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.no_early_palindrome
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.no_early_palindrome

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : orbit (N 0) 9 = N 9 := by
  exact h.terminal_value

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.terminal_value
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.terminal_value

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : Palindrome (N 9) := by
  exact h.terminal_palindrome

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.terminal_palindrome
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.terminal_palindrome

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : 10 ≤ columnSum (d 5) (W 5) 5 ∧
    10 ≤ columnSum (d 6) (W 6) 3 ∧
    10 ≤ columnSum (d 7) (W 7) 11 := by
  exact h.earlier_high

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.earlier_high
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.earlier_high

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ i, i < W 8 → columnSum (d 8) (W 8) i ≤ 9 := by
  exact h.final_low

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.final_low
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.final_low

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ExpandedGuard (columnSum (d 5) (W 5))
    (columnSum (d 6) (W 6)) (columnSum (d 7) (W 7)) (W 5) := by
  exact h.expanded_guard

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.expanded_guard
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.expanded_guard

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : t = 114 := by
  exact h.actual_age_label

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.actual_age_label
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.actual_age_label

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ q, q < 10 →
    (t - 8 + q) + 11 ≤ 4 * W q ∧ 2 * W q ≤ (t - 8 + q) + 7 := by
  exact h.clock_widths

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.clock_widths
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.clock_widths

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ q, q < 10 → 47 ≤ W q := by
  exact h.finite_checkpoint_width

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.finite_checkpoint_width
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.finite_checkpoint_width

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ q, q < 10 →
    N q % 9 = (196 * 2 ^ (t - 8 + q)) % 9 ∧ N q % 11 = 0 := by
  exact h.necessary_phase

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.necessary_phase
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.necessary_phase

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : columnSum (d 3) (W 3) 0 = 5 ∧
    columnSum (d 3) (W 3) 1 = 4 ∧ columnSum (d 3) (W 3) 2 = 9 := by
  exact h.prefix_b

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.prefix_b
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.prefix_b

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : columnSum (d 4) (W 4) 0 = 10 ∧
    columnSum (d 4) (W 4) 1 = 9 ∧ columnSum (d 4) (W 4) 2 = 9 := by
  exact h.prefix_g

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.prefix_g
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.prefix_g

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : columnSum (d 5) (W 5) 0 = 1 ∧
    columnSum (d 5) (W 5) 1 = 1 ∧ columnSum (d 5) (W 5) 2 = 0 := by
  exact h.prefix_e

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.prefix_e
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.prefix_e

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : columnSum (d 2) (W 2) 0 = 14 ∧
    columnSum (d 2) (W 2) 1 = 9 ∧ columnSum (d 2) (W 2) 2 = 9 := by
  exact h.prefix_a

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.prefix_a
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.prefix_a

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : columnSum (d 1) (W 1) 0 = 7 ∧
    columnSum (d 1) (W 1) 1 = 4 ∧ columnSum (d 1) (W 1) 2 = 9 := by
  exact h.prefix_y

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.prefix_y
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.prefix_y

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : columnSum (d 0) (W 0) 0 = 3 ∧
    columnSum (d 0) (W 0) 1 = 12 ∧ columnSum (d 0) (W 0) 2 = 9 := by
  exact h.prefix_z

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.prefix_z
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.prefix_z

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) :
    d 3 0 = 4 ∧ d 3 (W 3 - 1) = 1 ∧ d 3 1 = 0 ∧ d 3 2 = 0 ∧
    d 3 (W 3 - 2) = 4 ∧ d 3 (W 3 - 3) = 9 ∧ d 3 (W 3 - 4) = 9 ∧
    d 2 0 = 7 ∧ d 2 (W 2 - 1) = 7 ∧ d 2 1 = 4 ∧
    d 2 (W 2 - 2) = 5 ∧ d 2 2 = 9 ∧ d 2 (W 2 - 3) = 0 ∧
    d 1 0 = 3 ∧ d 1 (W 1 - 1) = 4 ∧ d 1 1 = 2 ∧
    d 1 (W 1 - 2) = 2 ∧ d 1 2 = 0 ∧ d 1 (W 1 - 3) = 9 := by
  exact h.initial_digit_ports

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.initial_digit_ports
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.initial_digit_ports

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) :
    carry (columnSum (d 2) (W 2)) 1 = 1 ∧
    carry (columnSum (d 2) (W 2)) 2 = 1 ∧
    carry (columnSum (d 2) (W 2)) 3 = 1 ∧
    carry (columnSum (d 2) (W 2)) (W 2 - 1) = 0 ∧
    carry (columnSum (d 2) (W 2)) (W 2 - 2) = 0 ∧
    carry (columnSum (d 2) (W 2)) (W 2 - 3) = 0 ∧
    carry (columnSum (d 1) (W 1)) 1 = 0 ∧
    carry (columnSum (d 1) (W 1)) 2 = 0 ∧
    carry (columnSum (d 1) (W 1)) 3 = 0 ∧
    carry (columnSum (d 1) (W 1)) (W 1 - 1) = 0 ∧
    carry (columnSum (d 1) (W 1)) (W 1 - 2) = 1 ∧
    carry (columnSum (d 1) (W 1)) (W 1 - 3) = 1 ∧
    carry (columnSum (d 0) (W 0)) 1 = 0 ∧
    carry (columnSum (d 0) (W 0)) 2 = 1 ∧
    carry (columnSum (d 0) (W 0)) 3 = 1 ∧
    carry (columnSum (d 0) (W 0)) (W 0 - 1) = 1 ∧
    carry (columnSum (d 0) (W 0)) (W 0 - 2) = 0 ∧
    carry (columnSum (d 0) (W 0)) (W 0 - 3) = 0 := by
  exact h.initial_carry_ports

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.initial_carry_ports
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.initial_carry_ports

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) :
    carry (nextColumns (columnSum (d 5) (W 5)) (W 5)) (W 5) = 0 := by
  exact h.literal_first_nongrowing

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.literal_first_nongrowing
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.literal_first_nongrowing

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) :
    carry (nextColumns (nextColumns (columnSum (d 5) (W 5)) (W 5)) (W 5))
      (W 5) = 0 := by
  exact h.literal_second_nongrowing

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.literal_second_nongrowing
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.literal_second_nongrowing

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ i, i < W 5 →
    nextColumns (nextColumns (columnSum (d 5) (W 5)) (W 5)) (W 5) i =
      columnSum (d 7) (W 7) i := by
  exact h.literal_second

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.literal_second
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.literal_second

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (h : PhysicalNineStepControl t N W d) : ∀ i, i < W 5 →
    nextColumns (nextColumns (nextColumns (columnSum (d 5) (W 5)) (W 5))
      (W 5)) (W 5) i = columnSum (d 8) (W 8) i := by
  exact h.literal_third

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.literal_third
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl.literal_third

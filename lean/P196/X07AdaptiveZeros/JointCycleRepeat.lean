import P196.X07AdaptiveZeros.JointCycle

/-!
The sharp relaxation cycle is reachable from the phase-16 three-coordinate
state and can be repeated for arbitrarily many prescribed rounds. A long
enough symbolic zero-band budget keeps every trace prefix at span at least
two. These are abstract budget facts, not an ordinary-number realization.
-/

namespace X07AdaptiveZeros.JointCycle

theorem run_append (s : State) (xs ys : List Input) :
    run s (xs ++ ys) =
      let first := run s xs
      let rest := run first.1 ys
      (rest.1, first.2 + rest.2) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons u us ih => simp [run, ih, Nat.add_assoc]

def repeats : Nat → List Input
  | 0 => []
  | n + 1 => cycleInputs ++ repeats n

theorem run_repeats (n : Nat) :
    run s0 (repeats n) = (s0, 6 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [repeats, run_append, cycle_certificate.2, ih,
        Nat.mul_succ, Nat.add_comm]

theorem repeats_length (n : Nat) : (repeats n).length = 8 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [repeats, cycle_certificate.1, ih, Nat.mul_succ, Nat.add_comm]

theorem initial_repeat_trace (n : Nat) :
    (entryInputs ++ repeats n).length = 6 + 8 * n ∧
    run initial (entryInputs ++ repeats n) = (s0, 3 + 6 * n) := by
  constructor
  · simp [initial_reaches_cycle.1, repeats_length]
  · simp [run_append, initial_reaches_cycle.2, run_repeats]

theorem prefix_cost_le (s : State) (headInputs tailInputs : List Input) :
    (run s headInputs).2 ≤ (run s (headInputs ++ tailInputs)).2 := by
  rw [run_append]
  dsimp
  omega

/-- The span-at-least-two restriction alone cannot remove this abstract
trace family: every prefix stays within a sufficiently large initial budget. -/
theorem phase16_prefix_reserve (n r : Nat) (headInputs tailInputs : List Input)
    (hpath : entryInputs ++ repeats n = headInputs ++ tailInputs)
    (hr : 6 * n + 13 ≤ r) :
    2 ≤ (r - 8) - (run initial headInputs).2 := by
  have hmono := prefix_cost_le initial headInputs tailInputs
  have htotal : (run initial (headInputs ++ tailInputs)).2 = 3 + 6 * n := by
    rw [← hpath, (initial_repeat_trace n).2]
  rw [htotal] at hmono
  omega

#print axioms run_append
#print axioms run_repeats
#print axioms initial_repeat_trace
#print axioms phase16_prefix_reserve

end X07AdaptiveZeros.JointCycle

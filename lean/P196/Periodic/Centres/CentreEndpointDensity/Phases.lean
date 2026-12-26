import P196.Periodic.Centres.CentreEndpointDensity.Actual

/-! Rotation and exact two-phase center behavior of endpoint cycles. -/
namespace CentreEndpointDensity
open PaperCentreEndpoints

theorem rotate_cycle (K p : Nat) (s : Nat → State) (k : Nat)
    (hc : Cycle K p s) : Cycle K p (fun i => phase p s (k + i)) := by
  refine ⟨hc.1, ?_⟩
  intro i hi
  have he := cycle_edge K p s hc (k + i)
  simpa only [phase, Nat.add_mod, Nat.mod_mod, Nat.add_assoc] using he

theorem rotated_phase (p : Nat) (s : Nat → State) (k t : Nat) :
    phase p (fun i => phase p s (k + i)) t = phase p s (k + t) := by
  simp [phase, Nat.add_mod]

private theorem digit36_values (d t : Nat) (hd : d = 3 ∨ d = 6) :
    digitIter d t = 3 ∨ digitIter d t = 6 := by
  induction t with
  | zero => exact hd
  | succ t ih =>
      rcases ih with ih | ih <;> simp [digitIter, ih, digitNext, middleCarry]

theorem cycle36_phase_pairs (K p : Nat) (s : Nat → State)
    (hc : Cycle K p s) (hd : (s 0).digit = 3 ∨ (s 0).digit = 6) (k : Nat) :
    ∃ d, (d = 6 ∨ d = 12) ∧ ∀ j,
      2 * (phase p s (k + 2 * j)).digit = d ∧
      2 * (phase p s (k + 2 * j + 1)).digit = 18 - d := by
  have hv := digit36_values (s 0).digit k hd
  have he : ∀ j, digitIter (s 0).digit (k + 2 * j) = digitIter (s 0).digit k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [show k + 2 * (j + 1) = (k + 2 * j) + 2 by omega, digitIter_add, ih]
        rcases hv with hv | hv <;> simp [hv, digitIter, digitNext, middleCarry]
  refine ⟨2 * digitIter (s 0).digit k, by rcases hv with hv | hv <;> omega, ?_⟩
  intro j
  rw [cycle_digit_iter K p s hc, cycle_digit_iter K p s hc, digitIter, he j]
  constructor
  · rfl
  · rcases hv with hv | hv <;> simp [hv, digitNext, middleCarry]

theorem cycle36_period_even (K p : Nat) (s : Nat → State)
    (hc : Cycle K p s) (hd : (s 0).digit = 3 ∨ (s 0).digit = 6) : p % 2 = 0 := by
  have hh := cycle_digit_period_divides K p s hc
  rcases hd with hd | hd <;> simp [digitPeriod, hd] at hh <;> omega

end CentreEndpointDensity

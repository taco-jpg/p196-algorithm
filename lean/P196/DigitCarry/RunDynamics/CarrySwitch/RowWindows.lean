import P196.DigitCarry.RunDynamics.CarrySwitch.RowEvolution

namespace N152CarrySeparation.CarrySwitchPhysicalWindows
open FoldedDecimal OverflowCarryNormalization
open N152CarrySeparation.CarrySwitchPhysicalEvolution
set_option autoImplicit false
set_option Elab.async false

/-- Time translation of the exact complete pair state.
This translates an actual time window, not the coefficients within a row. -/
theorem iterPairs_time_add (q : Nat → Nat) (L start k : Nat) :
    iterPairs q L (start+k) =
      iterPairs (rows q L start) (fullWidth q L start) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change
      (nextWidth (iterPairs q L (start+k)).2 (iterPairs q L (start+k)).1,
        nextColumns (iterPairs q L (start+k)).2 (iterPairs q L (start+k)).1) =
      (nextWidth
        (iterPairs (rows q L start) (fullWidth q L start) k).2
        (iterPairs (rows q L start) (fullWidth q L start) k).1,
        nextColumns
          (iterPairs (rows q L start) (fullWidth q L start) k).2
          (iterPairs (rows q L start) (fullWidth q L start) k).1)
    rw [ih]

/-- An eventual predicate on actual complete states remains true throughout
any actual window beginning after its threshold. The predicate may express
the caller's original carry-count budget; no such budget is proved here. -/
theorem eventual_state_window
    (q : Nat → Nat) (L threshold start : Nat)
    (P : Nat → (Nat → Nat) → Prop)
    (hP : ∀ t, threshold ≤ t → P (fullWidth q L t) (rows q L t))
    (hStart : threshold ≤ start) :
    ∀ k, P
      (fullWidth (rows q L start) (fullWidth q L start) k)
      (rows (rows q L start) (fullWidth q L start) k) := by
  intro k
  have hOriginal := hP (start+k) (by omega)
  have hShift := iterPairs_time_add q L start k
  exact (congrArg (fun state : Nat × (Nat → Nat) => P state.1 state.2)
    hShift).mp hOriginal

/-- The lower-time guard makes natural subtraction an exact window start.
It permits a fresh modulus at the start and identifies the terminal state
with the original state at time n. -/
theorem guarded_window_end
    (q : Nat → Nat) (L threshold n K : Nat)
    (hLate : threshold+K ≤ n) :
    threshold ≤ n-K ∧
      iterPairs (rows q L (n-K)) (fullWidth q L (n-K)) K =
        iterPairs q L n := by
  have hSplit : n-K+K = n := by omega
  have hShift := iterPairs_time_add q L (n-K) K
  rw [hSplit] at hShift
  exact ⟨by omega, hShift.symm⟩

#print axioms iterPairs_time_add
#print axioms eventual_state_window
#print axioms guarded_window_end

end N152CarrySeparation.CarrySwitchPhysicalWindows

import P196.DigitCarry.RunDynamics.CarrySwitch.RowEvolution
import P196.DigitCarry.RunDynamics.CarrySwitch.RowSeeds
import P196.DigitCarry.RunDynamics.CarrySwitch.FiniteBoundary
import P196.DigitCarry.RunDynamics.CarrySwitch.RowWindows

namespace N152CarrySeparation.CarrySwitchOriginalBoundary
open DecimalDigits FoldedDecimal
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchPhysicalWindows
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchFiniteBoundary
open N152CarrySeparation.CarrySwitchForwardCones
set_option autoImplicit false
set_option Elab.async false

/-- A literal low-carry switch bound on the twelve original input rows
bounds the internal coefficient boundaries of the original output row.
All reflected carries, row equations, width changes, and modulus saturation
are supplied by the unchanged admissible recurrence. -/
theorem original_twelve_step_boundary_count (q : Nat → Nat) (L B : Nat)
    (ha : Admissible L q)
    (hLow : ∀ t, t < 12 →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B) :
    (transitionSupport (halfWidth q L 12 - 1) (rows q L 12)).length ≤
      78 * (6 * B + 5) ∧
    (∀ i, 1 ≤ i → i < halfWidth q L 12 →
      i ∉ cone
        (concreteSeeds (low q L) (high q L) (halfWidth q L) (isF q L)) 12 →
      rows q L 12 i = rows q L 12 (i - 1)) := by
  have hMod := original_modulus_relations q L ha
  have hHigh : ∀ t, t < 12 →
      (transitionSupport (halfWidth q L t) (high q L t)).length ≤ B + 1 := by
    intro t ht
    have had := (original_row_bounds q L ha t).1
    have hData := physical_symmetric_seed_bound
      (rows q L t) (fullWidth q L t) B (!(isF q L t))
      had.2.2.1 had.2.2.2.1 (hLow t ht)
    exact hData.high_budget
  exact twelve_step_boundary_count
    (rows q L) (low q L) (high q L) (halfWidth q L) (isF q L) (modulus q L) B
    (fun t _ => original_row_step q L t ha)
    hMod.1 (fun t _ hF => hMod.2.1 t hF)
    (fun t _ hG => hMod.2.2.1 t hG)
    hLow hHigh (original_row_bounds q L ha 12).2.1 hMod.2.2.2.2

/-- The same original-row conclusion from the indexed low-switch sum.
No bound on the reflected track is an additional hypothesis. -/
theorem original_twelve_step_boundary_count_of_indexed_sum
    (q : Nat → Nat) (L B : Nat) (ha : Admissible L q)
    (hLow : ∀ t, t < 12 →
      ((List.range (halfWidth q L t)).map (fun j =>
        CarrySwitchBalance.changeBit (low q L t j)
          (low q L t (j + 1)))).sum ≤ B) :
    (transitionSupport (halfWidth q L 12 - 1) (rows q L 12)).length ≤
      78 * (6 * B + 5) := by
  apply (original_twelve_step_boundary_count q L B ha ?_).1
  intro t ht
  rw [transitionSupport_length_eq_sum]
  exact hLow t ht


/-- A literal eventual low-switch budget yields an eventual boundary bound
after exactly twelve additional original steps. Natural subtraction is
guarded before the fresh window modulus is introduced. -/
theorem eventual_original_boundary_count
    (q : Nat → Nat) (L B threshold : Nat) (ha : Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B) :
    ∀ n, threshold + 12 ≤ n →
      (transitionSupport (halfWidth q L n - 1) (rows q L n)).length ≤
        78 * (6 * B + 5) := by
  intro n hn
  obtain ⟨hStart, hEnd⟩ :=
    guarded_window_end q L threshold n 12 hn
  let Q := rows q L (n - 12)
  let W := fullWidth q L (n - 12)
  have had : Admissible W Q := (original_row_bounds q L ha (n - 12)).1
  have hWindow := eventual_state_window q L threshold (n - 12)
    (fun width row =>
      (transitionSupport (width / 2) (DecimalDigits.carry row)).length ≤ B)
    (fun t ht => hLow t ht) hStart
  have hLocal := (original_twelve_step_boundary_count Q W B had
    (fun t _ => hWindow t)).1
  have hCount := congrArg
    (fun state : Nat × (Nat → Nat) =>
      (transitionSupport (state.1 / 2 - 1) state.2).length) hEnd
  change (transitionSupport (halfWidth Q W 12 - 1) (rows Q W 12)).length =
    (transitionSupport (halfWidth q L n - 1) (rows q L n)).length at hCount
  exact hCount ▸ hLocal

#print axioms original_twelve_step_boundary_count
#print axioms original_twelve_step_boundary_count_of_indexed_sum
#print axioms eventual_original_boundary_count
end N152CarrySeparation.CarrySwitchOriginalBoundary

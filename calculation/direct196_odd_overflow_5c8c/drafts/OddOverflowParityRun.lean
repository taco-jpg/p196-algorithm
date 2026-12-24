import P196.Direct196Overflow.OddOverflowParityWitness
import P196.Direct196Overflow.ZeroGapBSecond
import P196.Direct196Overflow.RegularInverse

/-!
The concrete witness's middle returns the existing nine-run grammar to
state00. The transition relation below is written as membership in the
original edges; it is definitionally ZeroGapBFull.Edge. No alternate
grammar or decidability predicate is introduced.
-/
namespace Direct196Overflow.OddOverflowParityWitness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open ZeroGapBSecond (State edges)

/-- The six supplied edges, in the physical least-significant-first order. -/
theorem middle_run :
    RegularInverse.Run (fun s a r => (a,r) ∈ edges s)
      State.s00 middle State.s00 := by
  refine ⟨State.s01, by decide +kernel, ?_⟩
  refine ⟨State.s01, by decide +kernel, ?_⟩
  refine ⟨State.s11, by decide +kernel, ?_⟩
  refine ⟨State.s10, by decide +kernel, ?_⟩
  refine ⟨State.s10, by decide +kernel, ?_⟩
  exact ⟨State.s00, by decide +kernel, rfl⟩

/-- Full-word grammar and actual odd overflow do not force even source columns. -/
theorem symmetric_middle_parity_counterexample :
    ∃ q v : List Nat,
      q.length % 2 = 1 ∧
      P196.Agent2.OverflowFibers.ActualOverflowFiber 9
        (7 :: 7 :: (v ++ [7,7])) q ∧
      v.reverse = v ∧
      RegularInverse.Run (fun s a r => (a,r) ∈ edges s)
        State.s00 v State.s00 ∧
      ¬ (∀ a ∈ q, a % 2 = 0) := by
  refine ⟨source, middle, source_carry_and_centre.2.1, ?_,
    target_middle_shape.2.1, middle_run, source_not_all_even⟩
  rw [← target_middle_shape.1]
  exact actual_overflow_fiber

/-- This same counterexample has a canonical ordinary realization, the full
residue88 phase, a nonpalindromic five-source prefix, and a palindrome next.
No occurrence on the orbit of196 is asserted. -/
theorem ordinary_symmetric_middle_counterexample :
    ∃ n : Nat, ∃ d : Nat → Nat, ∃ q v : List Nat,
      DecimalDigits.Canonical n d 9 ∧
      (∀ i, i < 9 → DecimalDigits.columnSum d 9 i = q.getD i 0) ∧
      n % 99 = 88 ∧ 11 ∣ n ∧
      P196.Agent2.OverflowFibers.ActualOverflowFiber 9
        (7 :: 7 :: (v ++ [7,7])) q ∧
      v.reverse = v ∧ v.length = 6 ∧
      RegularInverse.Run (fun s a r => (a,r) ∈ edges s)
        State.s00 v State.s00 ∧
      ¬ (∀ a ∈ q, a % 2 = 0) ∧
      Agent8.stepWord (7 :: 7 :: (v ++ [7,7])) = nineWord ∧
      (∀ t, t < 5 → ¬ Lychrel196.Palindrome (Lychrel196.orbit n t)) ∧
      Lychrel196.Palindrome (Lychrel196.orbit n 5) := by
  refine ⟨initialNumber, rowDigits 0, source, middle,
    source_realization.1, source_realization.2.1,
    residue_phase.1, residue_phase.2, ?_,
    target_middle_shape.2.1, target_middle_shape.2.2, middle_run,
    source_not_all_even, ?_, first_palindrome_at_five.1,
    first_palindrome_at_five.2⟩
  · rw [← target_middle_shape.1]
    exact actual_overflow_fiber
  · rw [← target_middle_shape.1]
    exact target_no_overflow_to_nine.2

#print axioms middle_run
#print axioms symmetric_middle_parity_counterexample
#print axioms ordinary_symmetric_middle_counterexample

end Direct196Overflow.OddOverflowParityWitness

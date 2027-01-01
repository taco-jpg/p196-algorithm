import P196.DigitCarry.RunDynamics.CarrySwitch.OriginalRowBoundary
import P196.DigitCarry.Centres.ThreeRun.Count

/-! Exact attachment to the existing maximal-run definition.
The low-switch premise remains an explicit actual-orbit hypothesis. -/
namespace N152CarrySeparation.CarrySwitchOriginalRuns
open PaperThreeRun
open N152CarrySeparation.CarrySwitchBalance
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem runCount_ofFn_succ (q : Nat → Nat) (n : Nat) :
    runCount (List.ofFn (fun i : Fin (n + 1) => q i.val)) =
      ((List.range n).map (fun j =>
        changeBit (q j) (q (j + 1)))).sum + 1 := by
  induction n generalizing q with
  | zero =>
      simp only [List.ofFn_succ, List.ofFn_zero, runCount,
        List.range_zero, List.map_nil, List.sum_nil, Nat.zero_add]
  | succ n ih =>
      rw [List.ofFn_succ, runCount_cons]
      change
        runCount (List.ofFn (fun i : Fin (n + 1) => q (i.val + 1))) +
          (if (List.ofFn (fun i : Fin (n + 1) => q (i.val + 1))).head? =
            some (q 0) then 0 else 1) =
        ((List.range (n + 1)).map (fun j =>
          changeBit (q j) (q (j + 1)))).sum + 1
      have hHead :
          (List.ofFn (fun i : Fin (n + 1) => q (i.val + 1))).head? =
            some (q 1) := by
        simp only [List.ofFn_succ, List.head?_cons, Fin.val_zero, Nat.zero_add]
      rw [ih (fun j => q (j + 1)), hHead, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, List.sum_cons,
        Function.comp_def, Nat.succ_eq_add_one]
      by_cases h : q 0 = q 1
      · simp [changeBit, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · simp [changeBit, h, Ne.symm h, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm]

/-- The empty word has zero runs. Every nonempty literal coefficient word
has one more maximal run than its number of internal unequal adjacencies. -/
theorem runCount_coefficientWord (q : Nat → Nat) (m : Nat) :
    runCount (coefficientWord q m) =
      (transitionSupport (m - 1) q).length + (if m = 0 then 0 else 1) := by
  cases m with
  | zero =>
      simp [coefficientWord, runCount, transitionSupport]
  | succ m =>
      rw [transitionSupport_length_eq_sum]
      simpa only [coefficientWord, Nat.add_sub_cancel, Nat.succ_ne_zero,
        if_false] using runCount_ofFn_succ q m

/-- The existing maximal-run count of the actual half-row is eventually
bounded by the same original low-switch budget after twelve clocks. -/
theorem eventual_original_run_count
    (q : Nat → Nat) (L B threshold : Nat) (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B) :
    ∀ n, threshold + 12 ≤ n →
      runCount (halfWord (rows q L n) (fullWidth q L n)) ≤
        78 * (6 * B + 5) + 1 := by
  intro n hn
  have hBoundary := eventual_original_boundary_count q L B threshold ha hLow n hn
  change runCount (coefficientWord (rows q L n) (halfWidth q L n)) ≤
    78 * (6 * B + 5) + 1
  rw [runCount_coefficientWord]
  split <;> omega

/-- A bounded reduced run presentation of each sufficiently late actual
half-row, using the pre-existing expand/Reduced definitions and alphabet.
No finite template cycle or actual uniform low budget is asserted. -/
theorem eventual_original_reduced_runs
    (q : Nat → Nat) (L B threshold : Nat) (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B) :
    ∀ n, threshold + 12 ≤ n →
      ∃ rs : List PaperThreeRun.Run,
        Reduced rs ∧
        expand rs = halfWord (rows q L n) (fullWidth q L n) ∧
        rs.length ≤ 78 * (6 * B + 5) + 1 ∧
        (∀ a ∈ expand rs, a ≤ 18) := by
  intro n hn
  obtain ⟨rs, hReduced, hExpand⟩ :=
    reduced_exists (halfWord (rows q L n) (fullWidth q L n))
  refine ⟨rs, hReduced, hExpand, ?_, ?_⟩
  · rw [← runCount_expand rs hReduced, hExpand]
    exact eventual_original_run_count q L B threshold ha hLow n hn
  · intro a haMem
    rw [hExpand] at haMem
    change a ∈ List.ofFn
      (fun i : Fin (halfWidth q L n) => rows q L n i.val) at haMem
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp haMem
    rw [← hi]
    exact (original_row_bounds q L ha n).2.1 i.val i.isLt

#print axioms runCount_coefficientWord
#print axioms eventual_original_run_count
#print axioms eventual_original_reduced_runs
end N152CarrySeparation.CarrySwitchOriginalRuns

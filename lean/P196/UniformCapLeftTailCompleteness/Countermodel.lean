import P196.UniformCapLeftTailCompleteness.Complete

/-!
Explicit simultaneous sharpness witnesses for the anchored one-tail model.

Prior computational provenance: ffba608bf883/left_tail_research/temporal_tail.py
already produced greedy scalar example traces. The contribution here is the
Lean certificate for the saved exact traces, including simultaneous nonbulk
values at all 190 nonpinned phases. No new physical-cap search is performed.

Input: computation/extremal_paths.json
Input SHA256: a0502c802bc564f7df5c68ea8ba9096957ed0de681941e7aa84a4cc48ddfef0d
Generator: computation/generate_countermodel.py
The unrelated projected-loop count in the input is not asserted here.

These are scalar coefficients with existential local carries, not physical
cap words, an original First228 witness, or an ordinary decimal orbit.
-/

namespace UniformCapLeftTailCompleteness
open UniformCapLeftTailDomains UniformCapLeftTailDynamics
open N76UniformCapAccounting

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def path0 : List Nat := [
  2,8,17,12,5,15,11,1,8,12,5,15,11,8,17,9,
  14,10,2,8,17,12,5,10,2,8,17,12,5,12,6,8,
  17,12,5,15,11,1,8,12,5,15,11,8,17,9,14,10,
  2,8,17,12,5,9,2,8,17,12,5,12,6,8,17,12,
  5,15,11,2,4,12,5,15,11,8,17,9,14,10,2,8,
  17,12,5,9,2,8,17,12,5,15,11,1,8,12,5,15,
  11,2,4,12,5,15,11,8,17,12,5,10,2,8,17,12,
  5,9,2,8,17,12,5,15,11,1,8,12,5,15,11,8,
  17,9,14,10,2,8,17,12,5,10,2,8,17,12,5,12,
  6,8,17,12,5,15,11,1,8,12,5,15,11,8,17,9,
  14,10,2,8,17,12,5,9,2,8,17,12,5,12,6,8,
  17,12,5,15,11,2,4,12,5,15,11,8,17,9,14,10,
  2,8,17,12,5,9,2,8,17,12,5,15,11,1,8,12,
  5,15,11,2,4,12,5,15,11,8,17,12,5,10,2,8,
  17,12,5,9,2
]

private def path1 : List Nat := [
  4,8,16,10,1,6,13,3,16,10,1,6,13,3,7,9,
  10,6,13,3,7,12,5,6,13,3,7,10,1,6,13,8,
  16,10,1,6,13,3,16,10,1,6,13,3,7,9,10,6,
  13,3,7,10,1,1,4,8,16,10,1,6,13,8,16,10,
  1,6,13,6,12,10,1,6,13,3,7,9,10,6,13,3,
  7,10,1,1,4,8,16,10,1,6,13,3,16,10,1,6,
  13,6,12,10,1,6,13,3,7,12,5,6,13,3,7,10,
  1,1,4,8,16,10,1,6,13,3,16,10,1,6,13,3,
  7,9,10,6,13,3,7,12,5,6,13,3,7,10,1,6,
  13,8,16,10,1,6,13,3,16,10,1,6,13,3,7,9,
  10,6,13,3,7,10,1,1,4,8,16,10,1,6,13,8,
  16,10,1,6,13,6,12,10,1,6,13,3,7,9,10,6,
  13,3,7,10,1,1,4,8,16,10,1,6,13,3,16,10,
  1,6,13,6,12,10,1,6,13,3,7,12,5,6,13,3,
  7,10,1,1,4
]

/-- The selected saved trace includes both phase zero and the endpoint. -/
def extremalRows (r : Fin 2) : List Nat :=
  if r.val = 0 then path0 else path1

/-- Values outside the verified interval `0..228` are arbitrary defaults. -/
def extremalTrace (r : Fin 2) (t : Nat) : Nat :=
  (extremalRows r).getD t 0

theorem extremal_trace_length (r : Fin 2) : (extremalRows r).length = 229 := by
  have hc : ∀ r : Fin 2, (extremalRows r).length = 229 := by decide +kernel
  exact hc r

private theorem endpoints_checked : ∀ r : Fin 2,
    extremalTrace r 0 = uniformValue 0 r.val ∧
    extremalTrace r 228 = uniformValue 0 r.val := by decide +kernel

private theorem bounds_checked : ∀ r : Fin 2, ∀ t : Fin 229,
    extremalTrace r t.val ≤ 18 := by decide +kernel

private theorem edges_checked : ∀ r : Fin 2, ∀ t : Fin 228,
    extremalTrace r (t.val + 1) ∈
      phaseOutcomes r.val t.val (extremalTrace r t.val) := by decide +kernel

/-- Every exact scalar transition is checked, including the closing edge.
The canonical outcomes-to-phaseStep theorem supplies the physical-frame flags.
-/
theorem extremal_scalar_loop (r : Fin 2) :
    AnchoredScalarLoop r.val (extremalTrace r) := by
  refine ⟨(endpoints_checked r).1, (endpoints_checked r).2, ?_, ?_⟩
  · intro t ht
    exact bounds_checked r ⟨t, by omega⟩
  · intro t ht
    exact (phase_step_iff_mem_outcomes _ _ _ _).mpr (edges_checked r ⟨t, ht⟩)

/-- One fixed trace per rotation differs from the bulk at every nonpinned
phase simultaneously, and agrees at exactly the 38 certified pin phases.
-/
theorem extremal_bulk_iff_pinned (r : Fin 2) (t : Fin 228) :
    extremalTrace r t.val = uniformValue t.val r.val ↔
      t.val ∈ refinedPinPhases r.val := by
  have hc : ∀ r : Fin 2, ∀ t : Fin 228,
      extremalTrace r t.val = uniformValue t.val r.val ↔
        t.val ∈ refinedPinPhases r.val := by decide +kernel
  exact hc r t

def nonbulkCount (r : Nat) (p : Nat → Nat) : Nat :=
  ((List.range 228).filter (fun t => decide (p t ≠ uniformValue t r))).length

theorem extremal_nonbulk_count (r : Fin 2) :
    nonbulkCount r.val (extremalTrace r) = 190 := by
  have hc : ∀ r : Fin 2, nonbulkCount r.val (extremalTrace r) = 190 := by
    decide +kernel
  exact hc r

private theorem filter_length_le_of_imp (f g : Nat → Bool) (xs : List Nat)
    (h : ∀ x ∈ xs, f x = true → g x = true) :
    (xs.filter f).length ≤ (xs.filter g).length := by
  revert h
  induction xs with
  | nil =>
    intro _
    simp
  | cons a xs ih =>
    intro h
    have ht : ∀ x ∈ xs, f x = true → g x = true := by
      intro x hx
      exact h x (List.mem_cons_of_mem a hx)
    have hi := ih ht
    have ha := h a (by simp)
    by_cases hf : f a = true
    · have hg : g a = true := ha hf
      simpa [List.filter_cons, hf, hg] using Nat.succ_le_succ hi
    · by_cases hg : g a = true
      · simpa [List.filter_cons, hf, hg] using
          Nat.le_trans hi (Nat.le_succ (xs.filter g).length)
      · simpa [List.filter_cons, hf, hg] using hi

/-- No anchored scalar loop can differ from the bulk at a certified pin. -/
theorem scalar_loop_nonbulk_count_le (r : Fin 2) (p : Nat → Nat)
    (hp : AnchoredScalarLoop r.val p) : nonbulkCount r.val p ≤ 190 := by
  have himp : ∀ t ∈ List.range 228,
      decide (p t ≠ uniformValue t r.val) = true →
        decide (t ∉ refinedPinPhases r.val) = true := by
    intro t ht hne
    have ht228 : t < 228 := List.mem_range.mp ht
    have hne' : p t ≠ uniformValue t r.val := of_decide_eq_true hne
    have hnot : t ∉ refinedPinPhases r.val := by
      intro hpin
      exact hne' ((pinned_iff_universally_bulk r ⟨t, ht228⟩).mp hpin p hp)
    simpa only [decide_eq_true_eq] using hnot
  calc
    nonbulkCount r.val p ≤
        ((List.range 228).filter (fun t => decide (t ∉ refinedPinPhases r.val))).length :=
      filter_length_le_of_imp
        (fun t => decide (p t ≠ uniformValue t r.val))
        (fun t => decide (t ∉ refinedPinPhases r.val)) (List.range 228) himp
    _ = 190 := nonpinned_phase_count r

/-- The maximum number of nonbulk phases in this scalar model is exactly
190. This says nothing about realization by physical caps.
-/
theorem maximal_nonbulk_count (r : Fin 2) :
    (∀ p : Nat → Nat, AnchoredScalarLoop r.val p → nonbulkCount r.val p ≤ 190) ∧
      ∃ p : Nat → Nat, AnchoredScalarLoop r.val p ∧ nonbulkCount r.val p = 190 := by
  exact ⟨fun p hp => scalar_loop_nonbulk_count_le r p hp,
    ⟨extremalTrace r, extremal_scalar_loop r, extremal_nonbulk_count r⟩⟩

#print axioms extremal_trace_length
#print axioms extremal_scalar_loop
#print axioms extremal_bulk_iff_pinned
#print axioms extremal_nonbulk_count
#print axioms scalar_loop_nonbulk_count_le
#print axioms maximal_nonbulk_count

end UniformCapLeftTailCompleteness

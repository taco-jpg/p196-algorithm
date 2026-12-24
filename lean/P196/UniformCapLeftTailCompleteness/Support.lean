import P196.UniformCapLeftTailCompleteness.AllChecks

/-! Two-sided support of the existing anchored one-tail domains.
The exact finite checks are split into twelve bounded certificates. These
are projected paths; no physical cap existence follows. -/
namespace UniformCapLeftTailCompleteness
open UniformCapLeftTailDomains UniformCapLeftTailDynamics
open N76UniformCapAccounting
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

private theorem checked_components (r : Fin 2) (t : Fin 228) :
    successorCheck r.val t.val = true ∧
    predecessorCheck r.val t.val = true ∧
    boundedCheck r.val t.val = true ∧
    bulkCheck r.val t.val = true ∧
    alternativeCheck r.val t.val = true := by
  simpa only [allCheck, Bool.and_eq_true] using all_checked r t

theorem domain_successor (r : Fin 2) (t : Nat) (ht : t<228)
    (x : Nat) (hx : x∈admissibleLast r.val t) :
    ∃ y, y∈admissibleLast r.val (t+1) ∧ phaseStep r.val t x y := by
  exact (successor_check_spec r.val t).mp (checked_components r ⟨t,ht⟩).1 x hx

theorem domain_predecessor (r : Fin 2) (t : Nat) (ht : t<228)
    (y : Nat) (hy : y∈admissibleLast r.val (t+1)) :
    ∃ x, x∈admissibleLast r.val t ∧ phaseStep r.val t x y := by
  exact (predecessor_check_spec r.val t).mp (checked_components r ⟨t,ht⟩).2.1 y hy

theorem domain_endpoints (r : Fin 2) :
    admissibleLast r.val 0=[uniformValue 0 r.val] ∧
    admissibleLast r.val 228=[uniformValue 0 r.val] := by
  have hc : ∀ r : Fin 2,
      admissibleLast r.val 0=[uniformValue 0 r.val] ∧
      admissibleLast r.val 228=[uniformValue 0 r.val] := by decide +kernel
  exact hc r

theorem domain_bound (r : Fin 2) (t : Nat) (ht : t≤228)
    (x : Nat) (hx : x∈admissibleLast r.val t) : x≤18 := by
  by_cases he : t=228
  · subst t
    rw [(domain_endpoints r).2] at hx
    have hx' : x=uniformValue 0 r.val := List.mem_singleton.mp hx
    rw [hx']
    have hb : ∀ r : Fin 2, uniformValue 0 r.val≤18 := by decide +kernel
    exact hb r
  · have hlt : t<228 := by omega
    have hc : ∀ a∈admissibleLast r.val t, a≤18 := by
      simpa only [boundedCheck,List.all_eq_true,decide_eq_true_eq]
        using (checked_components r ⟨t,hlt⟩).2.2.1
    exact hc x hx

theorem bulk_mem_domain (r : Fin 2) (t : Fin 228) :
    uniformValue t.val r.val∈admissibleLast r.val t.val := by
  simpa only [bulkCheck,decide_eq_true_eq] using (checked_components r t).2.2.2.1

theorem pinned_domain (r : Fin 2) (t : Fin 228)
    (h : t.val∈refinedPinPhases r.val) :
    admissibleLast r.val t.val=[uniformValue t.val r.val] := by
  simpa only [alternativeCheck,if_pos h,decide_eq_true_eq]
    using (checked_components r t).2.2.2.2

theorem nonpinned_alternative (r : Fin 2) (t : Fin 228)
    (h : t.val∉refinedPinPhases r.val) :
    ∃ x∈admissibleLast r.val t.val, x≠uniformValue t.val r.val := by
  simpa only [alternativeCheck,if_neg h,List.any_eq_true,decide_eq_true_eq]
    using (checked_components r t).2.2.2.2

theorem nonpinned_phase_count (r : Fin 2) :
    ((List.range 228).filter (fun t => decide (t∉refinedPinPhases r.val))).length=190 := by
  have hc : ∀ r : Fin 2,
      ((List.range 228).filter (fun t => decide (t∉refinedPinPhases r.val))).length=190 := by
    decide +kernel
  exact hc r

#print axioms domain_successor
#print axioms domain_predecessor
#print axioms domain_endpoints
#print axioms domain_bound
#print axioms bulk_mem_domain
#print axioms pinned_domain
#print axioms nonpinned_alternative
#print axioms nonpinned_phase_count
end UniformCapLeftTailCompleteness

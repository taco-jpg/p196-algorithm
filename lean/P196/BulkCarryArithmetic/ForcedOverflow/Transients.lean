import P196.BulkCarryArithmetic.ForcedOverflow.Lifting

/-! The precise transient qualification for the residue-to-coefficient lift.
A recurrent initial residue gives the recurrent coefficient lift after one
step. An arbitrary all-time saturated period-four input needs at most two. -/

namespace PaperForcedOverflow

open PaperBulkFixedPoints PaperMixedCarries PaperAffineDynamics

theorem one_step_lift3 {q v c h : Row} (s : CyclicStep 3 true q v c h)
    (hq : Saturated q) (hr : Class3 (project3 q)) :
    Class3 (project3 q) ∧ v = coefficientRow3 (project3 q) := by
  refine ⟨hr, ?_⟩
  rw [saturated_output s.toStep hq, coefficient3_project q s.coefficients_periodic]

theorem one_step_lift4 {q v c h : Row} (s : CyclicStep 4 true q v c h)
    (hq : Saturated q) (hr : Class4 (project4 q)) :
    Class4 (project4 q) ∧ v = coefficientRow4 (project4 q) := by
  refine ⟨hr, ?_⟩
  rw [saturated_output s.toStep hq, coefficient4_project q s.coefficients_periodic]

theorem actual3_after_one (q c h : Nat → Row)
    (hs : ∀ t, CyclicStep 3 true (q t) (q (t + 1)) (c t) (h t))
    (ha : ∀ t, Saturated (q t)) :
    ∃ x : State3, Class3 x ∧ q 1 = coefficientRow3 x := by
  exact ⟨project3 (q 0), one_step_lift3 (hs 0) (ha 0) (actual_class3 q c h hs ha 0)⟩

theorem actual4_residue_after_one (q c h : Nat → Row)
    (hs : ∀ t, CyclicStep 4 true (q t) (q (t + 1)) (c t) (h t))
    (ha : ∀ t, Saturated (q t)) : Class4 (project4 (q 1)) := by
  have hav : Avoid4 (project4 (q 0)) := by
    intro t
    rw [← actual_project4 q c h hs ha 0 t]
    exact saturated_project4 _ (ha _)
  have hc := ((avoid4_iff _).mp hav).2
  have he := actual_project4 q c h hs ha 0 1
  simpa [iter] using he ▸ hc

theorem actual4_after_two (q c h : Nat → Row)
    (hs : ∀ t, CyclicStep 4 true (q t) (q (t + 1)) (c t) (h t))
    (ha : ∀ t, Saturated (q t)) :
    ∃ x : State4, Class4 x ∧ q 2 = coefficientRow4 x := by
  exact ⟨project4 (q 1), one_step_lift4 (hs 1) (ha 1) (actual4_residue_after_one q c h hs ha)⟩

#print axioms one_step_lift3
#print axioms one_step_lift4
#print axioms actual3_after_one
#print axioms actual4_after_two

end PaperForcedOverflow

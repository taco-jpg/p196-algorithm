import P196.BulkCarryArithmetic.ForcedOverflow.Semantics
import P196.BulkCarryArithmetic.ForcedOverflow.Classification

/-! Both directions of the recurrent residue/coefficient correspondence,
including actual cyclic schoolbook paths and preservation of least time periods. -/

namespace PaperForcedOverflow

open PaperBulkFixedPoints PaperMixedCarries PaperAffineDynamics PaperPermutationReturns

theorem coefficient3_injective (x y : State3) (he : coefficientRow3 x = coefficientRow3 y) : x = y := by
  apply next3_injective
  have h := congrArg project3 he
  rwa [project3_coefficient, project3_coefficient] at h

theorem coefficient4_injective (x y : State4) (hx : AlternatingZero x) (hy : AlternatingZero y)
    (he : coefficientRow4 x = coefficientRow4 y) : x = y := by
  apply next4_injective x y hx hy
  have h := congrArg project4 he
  rwa [project4_coefficient, project4_coefficient] at h

theorem iter_coefficient3 (x : State3) (t : Nat) :
    iter forced (coefficientRow3 x) t = coefficientRow3 (iter next3 x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change forced (iter forced (coefficientRow3 x) t) = coefficientRow3 (next3 (iter next3 x t))
    rw [ih, forced_coefficient3]

theorem iter_coefficient4 (x : State4) (t : Nat) :
    iter forced (coefficientRow4 x) t = coefficientRow4 (iter next4 x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change forced (iter forced (coefficientRow4 x) t) = coefficientRow4 (next4 (iter next4 x t))
    rw [ih, forced_coefficient4]

theorem coefficient3_all_saturated (x : State3) (hx : Class3 x) (t : Nat) :
    Saturated (coefficientRow3 (iter next3 x t)) := by
  have ht := class3_iter x hx t
  exact coefficient3_saturated _ ((avoid3_iff _).mpr ht 0) ((avoid3_iff _).mpr ht 1)

theorem coefficient4_all_saturated (x : State4) (hx : Class4 x) (t : Nat) :
    Saturated (coefficientRow4 (iter next4 x t)) := by
  have ht := class4_iter x hx t
  exact coefficient4_saturated _ (((avoid4_image_iff _).mpr ht).2 0)
    (((avoid4_image_iff _).mpr ht).2 1)

theorem coefficient3_actual_orbit (x : State3) (hx : Class3 x) (t : Nat) :
    CyclicStep 3 true (coefficientRow3 (iter next3 x t)) (coefficientRow3 (iter next3 x (t + 1)))
      (lowCarry (coefficientRow3 (iter next3 x t))) (highCarry (coefficientRow3 (iter next3 x t))) := by
  have ht := class3_iter x hx t
  exact coefficient3_actual_step _ ((avoid3_iff _).mpr ht 0) ((avoid3_iff _).mpr ht 1)

theorem coefficient4_actual_orbit (x : State4) (hx : Class4 x) (t : Nat) :
    CyclicStep 4 true (coefficientRow4 (iter next4 x t)) (coefficientRow4 (iter next4 x (t + 1)))
      (lowCarry (coefficientRow4 (iter next4 x t))) (highCarry (coefficientRow4 (iter next4 x t))) := by
  have ht := class4_iter x hx t
  exact coefficient4_actual_step _ (((avoid4_image_iff _).mpr ht).2 0)
    (((avoid4_image_iff _).mpr ht).2 1)

theorem coefficient3_returns_iff (x : State3) (hx : Class3 x) (t : Nat) :
    iter forced (coefficientRow3 x) t = coefficientRow3 x ↔ period3 x ∣ t := by
  rw [iter_coefficient3]
  constructor
  · intro he
    exact (returns3_iff x hx t).mp (coefficient3_injective _ _ he)
  · intro ht
    rw [(returns3_iff x hx t).mpr ht]

theorem coefficient4_returns_iff (x : State4) (hx : Class4 x) (t : Nat) :
    iter forced (coefficientRow4 x) t = coefficientRow4 x ↔ period4 x ∣ t := by
  rw [iter_coefficient4]
  constructor
  · intro he
    exact (returns4_iff x hx t).mp
      (coefficient4_injective _ _ (class4_iter x hx t).1 hx.1 he)
  · intro ht
    rw [(returns4_iff x hx t).mpr ht]

theorem actual_project3 (q c h : Nat → Row)
    (hs : ∀ t, CyclicStep 3 true (q t) (q (t + 1)) (c t) (h t))
    (ha : ∀ t, Saturated (q t)) (start t : Nat) :
    project3 (q (start + t)) = iter next3 (project3 (q start)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show start + (t + 1) = (start + t) + 1 by omega,
      saturated_output (hs (start + t)).toStep (ha (start + t)),
      project3_forced _ (hs (start + t)).coefficients_periodic, ih]
    rfl

theorem actual_project4 (q c h : Nat → Row)
    (hs : ∀ t, CyclicStep 4 true (q t) (q (t + 1)) (c t) (h t))
    (ha : ∀ t, Saturated (q t)) (start t : Nat) :
    project4 (q (start + t)) = iter next4 (project4 (q start)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show start + (t + 1) = (start + t) + 1 by omega,
      saturated_output (hs (start + t)).toStep (ha (start + t)),
      project4_forced _ (hs (start + t)).coefficients_periodic, ih]
    rfl

theorem actual_return_periodic (q c h : Nat → Row)
    (hs : ∀ t, Step true (q t) (q (t + 1)) (c t) (h t))
    (ha : ∀ t, Saturated (q t)) (n : Nat) (hn : q n = q 0) (t : Nat) : q (n + t) = q t := by
  have he : iter forced (q 0) n = q 0 := (actual_orbit_eq q c h hs ha n).symm.trans hn
  rw [actual_orbit_eq q c h hs ha (n + t), iter_add, he, ← actual_orbit_eq q c h hs ha t]

theorem actual_class3 (q c h : Nat → Row)
    (hs : ∀ t, CyclicStep 3 true (q t) (q (t + 1)) (c t) (h t))
    (ha : ∀ t, Saturated (q t)) (start : Nat) : Class3 (project3 (q start)) := by
  apply (avoid3_iff _).mp
  intro t
  rw [← actual_project3 q c h hs ha start t]
  exact saturated_project3 _ (ha _)

theorem actual_recurrent_class4 (q c h : Nat → Row)
    (hs : ∀ t, CyclicStep 4 true (q t) (q (t + 1)) (c t) (h t))
    (ha : ∀ t, Saturated (q t)) (n : Nat) (hn : 0 < n) (hreturn : q n = q 0)
    (start : Nat) : Class4 (project4 (q start)) := by
  apply (recurrent_avoid4_iff _).mp
  refine ⟨?_, n, hn, ?_⟩
  · intro t
    rw [← actual_project4 q c h hs ha start t]
    exact saturated_project4 _ (ha _)
  · rw [← actual_project4 q c h hs ha start n, Nat.add_comm start n,
      actual_return_periodic q c h (fun t => (hs t).toStep) ha n hreturn start]

/-- Every actual recurrent saturated period-three coefficient row has one
and only one residue-cycle predecessor lift in the exact classified set. -/
theorem actual_cycle3_lift (q c h : Nat → Row)
    (hs : ∀ t, CyclicStep 3 true (q t) (q (t + 1)) (c t) (h t))
    (ha : ∀ t, Saturated (q t)) (n : Nat) (hn : 0 < n) (hreturn : q n = q 0) :
    ∃ x : State3, Class3 x ∧ q 0 = coefficientRow3 x ∧
      ∀ y : State3, Class3 y → q 0 = coefficientRow3 y → x = y := by
  let t := n - 1
  let x := project3 (q t)
  have hx : Class3 x := actual_class3 q c h hs ha t
  have he : q 0 = coefficientRow3 x := by
    rw [← hreturn, show n = t + 1 by unfold t; omega,
      saturated_output (hs t).toStep (ha t)]
    exact (coefficient3_project (q t) (hs t).coefficients_periodic).symm
  refine ⟨x, hx, he, ?_⟩
  intro y hy hey
  exact coefficient3_injective x y (he.symm.trans hey)

/-- Period four requires recurrence. No all-time avoiding transient outside
the alternating-zero image is silently included in the recurrent census. -/
theorem actual_cycle4_lift (q c h : Nat → Row)
    (hs : ∀ t, CyclicStep 4 true (q t) (q (t + 1)) (c t) (h t))
    (ha : ∀ t, Saturated (q t)) (n : Nat) (hn : 0 < n) (hreturn : q n = q 0) :
    ∃ x : State4, Class4 x ∧ q 0 = coefficientRow4 x ∧
      ∀ y : State4, Class4 y → q 0 = coefficientRow4 y → x = y := by
  let t := n - 1
  let x := project4 (q t)
  have hx : Class4 x := actual_recurrent_class4 q c h hs ha n hn hreturn t
  have he : q 0 = coefficientRow4 x := by
    rw [← hreturn, show n = t + 1 by unfold t; omega,
      saturated_output (hs t).toStep (ha t)]
    exact (coefficient4_project (q t) (hs t).coefficients_periodic).symm
  refine ⟨x, hx, he, ?_⟩
  intro y hy hey
  exact coefficient4_injective x y hx.1 hy.1 (he.symm.trans hey)

#print axioms coefficient3_actual_orbit
#print axioms coefficient4_actual_orbit
#print axioms coefficient3_returns_iff
#print axioms coefficient4_returns_iff
#print axioms actual_cycle3_lift
#print axioms actual_cycle4_lift

end PaperForcedOverflow

import P196.BulkCarryArithmetic.ForcedOverflow.Spatial
import P196.BulkCarryArithmetic.ForcedOverflow.Transients
import P196.BulkCarryArithmetic.ForcedOverflow.CycleRepresentatives
import P196.BulkCarryArithmetic.ForcedOverflow.MixedConstraint

/-! REPORT_214 Section 5: complete recurrent saturated forced-overflow
classification in the actual integer-indexed cyclic schoolbook relation.
These are bulk coefficient cycles, not indefinitely overflowing finite integers. -/

namespace PaperForcedOverflow

open PaperBulkFixedPoints PaperMixedCarries PaperAffineDynamics

/-- Recurrence is witnessed by an actual cyclic carry path, at every phase,
with a positive return to the original coefficient row. -/
def ActualRecurrent (p : Nat) (q : Row) : Prop :=
  ∃ qs cs hs : Nat → Row, ∃ n : Nat,
    qs 0 = q ∧ 0 < n ∧
    (∀ t, CyclicStep p true (qs t) (qs (t + 1)) (cs t) (hs t)) ∧
    (∀ t, Saturated (qs t)) ∧ qs n = qs 0

/-- Exact surjectivity and necessity, together with `coefficient3_injective`,
identify all 92 classified codes with distinct actual recurrent rows. -/
theorem actual_recurrent3_iff (q : Row) :
    ActualRecurrent 3 q ↔ ∃ x : State3, Class3 x ∧ q = coefficientRow3 x := by
  constructor
  · rintro ⟨qs, cs, hs, n, hq, hn, hsteps, hsat, hret⟩
    obtain ⟨x, hx, he, _⟩ := actual_cycle3_lift qs cs hs hsteps hsat n hn hret
    exact ⟨x, hx, hq.symm.trans he⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(fun t => coefficientRow3 (iter next3 x t)),
      (fun t => lowCarry (coefficientRow3 (iter next3 x t))),
      (fun t => highCarry (coefficientRow3 (iter next3 x t))), period3 x,
      rfl, (cycle3_exact x hx).1, coefficient3_actual_orbit x hx,
      coefficient3_all_saturated x hx, ?_⟩
    exact congrArg (coefficientRow3) (cycle3_exact x hx).2.1

/-- The alternating-zero condition is derived for every actual recurrent
period-four row; it is not imposed on unclassified initial coefficient data. -/
theorem actual_recurrent4_iff (q : Row) :
    ActualRecurrent 4 q ↔ ∃ x : State4, Class4 x ∧ q = coefficientRow4 x := by
  constructor
  · rintro ⟨qs, cs, hs, n, hq, hn, hsteps, hsat, hret⟩
    obtain ⟨x, hx, he, _⟩ := actual_cycle4_lift qs cs hs hsteps hsat n hn hret
    exact ⟨x, hx, hq.symm.trans he⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(fun t => coefficientRow4 (iter next4 x t)),
      (fun t => lowCarry (coefficientRow4 (iter next4 x t))),
      (fun t => highCarry (coefficientRow4 (iter next4 x t))), period4 x,
      rfl, (cycle4_exact x hx).1, coefficient4_actual_orbit x hx,
      coefficient4_all_saturated x hx, ?_⟩
    exact congrArg (coefficientRow4) (cycle4_exact x hx).2.1

theorem actual_recurrent3_periods (q : Row) (hq : ActualRecurrent 3 q) :
    ∃ p, (p = 2 ∨ p = 6) ∧ ∀ t, iter forced q t = q ↔ p ∣ t := by
  obtain ⟨x, hx, rfl⟩ := (actual_recurrent3_iff q).mp hq
  refine ⟨period3 x, ?_, coefficient3_returns_iff x hx⟩
  unfold period3
  split <;> simp

theorem actual_recurrent4_periods (q : Row) (hq : ActualRecurrent 4 q) :
    ∃ p, (p = 2 ∨ p = 6 ∨ p = 24) ∧ ∀ t, iter forced q t = q ↔ p ∣ t := by
  obtain ⟨x, hx, rfl⟩ := (actual_recurrent4_iff q).mp hq
  refine ⟨period4 x, ?_, coefficient4_returns_iff x hx⟩
  unfold period4
  split
  · simp
  · split <;> simp

theorem actual_recurrent3_spatial (q : Row) (hq : ActualRecurrent 3 q) :
    RowSpatial 3 q ↔ ¬ ∀ i, q i = q 0 := by
  obtain ⟨x, hx, rfl⟩ := (actual_recurrent3_iff q).mp hq
  rw [coefficient3_spatial_iff, spatial3_certificate x hx, coefficient3_constant_iff]

theorem actual_recurrent4_spatial (q : Row) (hq : ActualRecurrent 4 q) :
    RowSpatial 4 q ↔ ¬ ∀ i, q i = q 0 := by
  obtain ⟨x, hx, rfl⟩ := (actual_recurrent4_iff q).mp hq
  rw [coefficient4_spatial_iff x hx.1, spatial4_certificate x hx,
    coefficient4_constant_iff x hx.1]

/-- State counts are counts of distinct actual coefficient rows by the two
proved bijections above. The remaining class/time/spatial cycle counts are
the exact census certificates, with canonical-orbit existence and uniqueness. -/
theorem recurrent_state_counts :
    count3 (fun x => decide (Class3 x)) = 92 ∧
    count4 (fun x => decide (Class4 x)) = 152 := by
  constructor
  · have h := congrArg (fun l : List Nat => l.getD 0 0) census3_certificate
    simpa [List.getD] using h
  · have h := congrArg (fun l : List Nat => l.getD 0 0) census4_certificate
    simpa [census4Predicates, List.getD] using h

theorem genuine_spatial_cycle_counts :
    count3 (fun x => decide (Class3 x ∧ Canon3 x ∧ Spatial3 x ∧ period3 x = 2)) = 3 ∧
    count3 (fun x => decide (Class3 x ∧ Canon3 x ∧ Spatial3 x ∧ period3 x = 6)) = 13 ∧
    count4 (fun x => decide (Class4 x ∧ Canon4 x ∧ Spatial4 x ∧ period4 x = 24)) = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun l : List Nat => l.getD 11 0) census3_certificate
    simpa [List.getD] using h
  · have h := congrArg (fun l : List Nat => l.getD 12 0) census3_certificate
    simpa [List.getD] using h
  · have h := congrArg (fun l : List Nat => l.getD 13 0) census4_certificate
    simpa [census4Predicates, List.getD] using h

#print axioms actual_recurrent3_iff
#print axioms actual_recurrent4_iff
#print axioms actual_recurrent3_periods
#print axioms actual_recurrent4_periods
#print axioms actual_recurrent3_spatial
#print axioms actual_recurrent4_spatial
#print axioms recurrent_state_counts
#print axioms genuine_spatial_cycle_counts

end PaperForcedOverflow

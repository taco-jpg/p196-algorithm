import P196.BulkCarryArithmetic.ForcedOverflow.Certificates3
import P196.BulkCarryArithmetic.ForcedOverflow.Certificates4

/-! Full finite map orders turn the checked predicates into all-time
avoidance theorems and exact, unbounded temporal return classifications. -/

namespace PaperForcedOverflow

open PaperAffineDynamics PaperPermutationReturns

def Avoid3 (x : State3) : Prop := ∀ t : Nat, Safe3 (iter next3 x t)
def Avoid4 (x : State4) : Prop := ∀ t : Nat, Safe4 (iter next4 x t)

theorem avoid3_iff (x : State3) : Avoid3 x ↔ Class3 x := by
  constructor
  · intro h; exact (class3_certificate x).mpr (fun t => h t.val)
  · intro h t
    rw [iter_mod_period next3 x 18 (order3_certificate x) t]
    exact (class3_certificate x).mp h ⟨t % 18, Nat.mod_lt _ (by decide)⟩

theorem avoid4_image_iff (x : State4) : AlternatingZero x ∧ Avoid4 x ↔ Class4 x := by
  constructor
  · rintro ⟨ha, h⟩
    exact (class4_certificate x).mpr ⟨ha, fun t => h t.val⟩
  · intro h
    obtain ⟨ha, ht⟩ := (class4_certificate x).mp h
    refine ⟨ha, ?_⟩
    intro t
    rw [iter_mod_period next4 x 24 (order4_certificate x ha) t]
    exact ht ⟨t % 24, Nat.mod_lt _ (by decide)⟩

/-- Outside the image there may be one residue transient. This theorem does
not identify it with a recurrent coefficient lift prematurely. -/
theorem avoid4_iff (x : State4) : Avoid4 x ↔ Safe4 x ∧ Class4 (next4 x) := by
  constructor
  · intro h
    refine ⟨h 0, (avoid4_image_iff _).mp ⟨image4_certificate x, ?_⟩⟩
    intro t
    change Safe4 (iter next4 (iter next4 x 1) t)
    rw [← iter_add]
    exact h (1 + t)
  · rintro ⟨hs, hc⟩ t
    cases t with
    | zero => exact hs
    | succ t =>
      have h := (avoid4_image_iff _).mpr hc
      rw [show t + 1 = 1 + t by omega, iter_add]
      exact h.2 t

theorem class3_next (x : State3) (hx : Class3 x) : Class3 (next3 x) := by
  apply (avoid3_iff _).mp
  intro t
  change Safe3 (iter next3 (iter next3 x 1) t)
  rw [← iter_add]
  exact (avoid3_iff _).mpr hx (1 + t)

theorem class4_next (x : State4) (hx : Class4 x) : Class4 (next4 x) :=
  ((avoid4_iff x).mp ((avoid4_image_iff x).mpr hx).2).2

theorem class3_iter (x : State3) (hx : Class3 x) (t : Nat) : Class3 (iter next3 x t) := by
  induction t with
  | zero => exact hx
  | succ t ih => exact class3_next _ ih

theorem class4_iter (x : State4) (hx : Class4 x) (t : Nat) : Class4 (iter next4 x t) := by
  induction t with
  | zero => exact hx
  | succ t ih => exact class4_next _ ih

theorem cycle3_exact (x : State3) (hx : Class3 x) : CycleLength next3 x (period3 x) :=
  minimalCheck_cycle _ _ _ (period3_certificate x hx)

theorem cycle4_exact (x : State4) (hx : Class4 x) : CycleLength next4 x (period4 x) :=
  minimalCheck_cycle _ _ _ (period4_certificate x hx)

theorem returns3_iff (x : State3) (hx : Class3 x) (t : Nat) :
    iter next3 x t = x ↔ period3 x ∣ t := by
  constructor
  · exact cycle_length_dvd next3 x (period3 x) t (cycle3_exact x hx)
  · rintro ⟨k, rfl⟩
    exact iter_period_mul next3 x (period3 x) k (cycle3_exact x hx).2.1

theorem returns4_iff (x : State4) (hx : Class4 x) (t : Nat) :
    iter next4 x t = x ↔ period4 x ∣ t := by
  constructor
  · exact cycle_length_dvd next4 x (period4 x) t (cycle4_exact x hx)
  · rintro ⟨k, rfl⟩
    exact iter_period_mul next4 x (period4 x) k (cycle4_exact x hx).2.1

theorem next3_injective (x y : State3) (he : next3 x = next3 y) : x = y := by
  have h := congrArg (fun z => iter next3 z 17) he
  change iter next3 (iter next3 x 1) 17 = iter next3 (iter next3 y 1) 17 at h
  rw [← iter_add, ← iter_add, order3_certificate, order3_certificate] at h
  exact h

theorem next4_injective (x y : State4) (hx : AlternatingZero x) (hy : AlternatingZero y)
    (he : next4 x = next4 y) : x = y := by
  have h := congrArg (fun z => iter next4 z 23) he
  change iter next4 (iter next4 x 1) 23 = iter next4 (iter next4 y 1) 23 at h
  rw [← iter_add, ← iter_add, order4_certificate x hx, order4_certificate y hy] at h
  exact h

theorem recurrent4_image (x : State4) (t : Nat) (ht : 0 < t) (he : iter next4 x t = x) :
    AlternatingZero x := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [← he]
  exact image4_certificate (iter next4 x n)

theorem recurrent_avoid4_iff (x : State4) :
    (Avoid4 x ∧ ∃ t, 0 < t ∧ iter next4 x t = x) ↔ Class4 x := by
  constructor
  · rintro ⟨ha, t, ht, he⟩
    exact (avoid4_image_iff x).mp ⟨recurrent4_image x t ht he, ha⟩
  · intro hx
    exact ⟨((avoid4_image_iff x).mpr hx).2, 24, by decide,
      order4_certificate x ((avoid4_image_iff x).mpr hx).1⟩

#print axioms avoid3_iff
#print axioms avoid4_image_iff
#print axioms avoid4_iff
#print axioms returns3_iff
#print axioms returns4_iff
#print axioms recurrent_avoid4_iff

end PaperForcedOverflow

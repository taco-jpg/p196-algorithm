import P196.BulkCarryArithmetic.ForcedOverflow.Classification

/-! The finite census uses one least-coded state per temporal orbit. Existence
and uniqueness below justify counting these representatives as cycles. -/

namespace PaperForcedOverflow

open PaperAffineDynamics PaperPermutationReturns

def CanonicalPhase {r : Nat} (f : Fin r → Fin r) (x : Fin r) : Prop :=
  ∀ t : Nat, x.val ≤ (iter f x t).val

theorem finite_canonical_iff {r : Nat} (f : Fin r → Fin r) (x : Fin r) (p : Nat)
    (hp : 0 < p) (he : iter f x p = x) :
    (∀ t : Fin p, x.val ≤ (iter f x t.val).val) ↔ CanonicalPhase f x := by
  constructor
  · intro h t
    rw [iter_mod_period f x p he t]
    exact h ⟨t % p, Nat.mod_lt _ hp⟩
  · intro h t; exact h t.val

theorem canonical_phase_exists {r : Nat} (f : Fin r → Fin r) (x : Fin r) (p : Nat)
    (hp : 0 < p) (he : iter f x p = x) :
    ∃ t, t < p ∧ CanonicalPhase f (iter f x t) := by
  let values := (List.range p).map (fun t => (iter f x t).val)
  have hm : (iter f x 0).val ∈ values := List.mem_map.mpr ⟨0, List.mem_range.mpr hp, rfl⟩
  have hsome : ∃ m, values.min? = some m := by
    cases h : values.min? with
    | none =>
      have hn := List.min?_eq_none_iff.mp h
      rw [hn] at hm
      contradiction
    | some m => exact ⟨m, rfl⟩
  obtain ⟨m, hmin⟩ := hsome
  obtain ⟨hmem, hbound⟩ := List.min?_eq_some_iff'.mp hmin
  obtain ⟨t, ht, hvalue⟩ := List.mem_map.mp hmem
  refine ⟨t, List.mem_range.mp ht, ?_⟩
  intro u
  rw [← iter_add, iter_mod_period f x p he (t + u), hvalue]
  apply hbound
  exact List.mem_map.mpr ⟨(t + u) % p, List.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩

theorem canonical_phase_unique {r : Nat} (f : Fin r → Fin r) (x y : Fin r) (p : Nat)
    (hp : 0 < p) (he : iter f x p = x) (hx : CanonicalPhase f x) (hy : CanonicalPhase f y)
    (hxy : ∃ t, iter f x t = y) : x = y := by
  obtain ⟨t, ht⟩ := hxy
  have hle : x.val ≤ y.val := by rw [← ht]; exact hx t
  have hmod : (t + (p - t % p)) % p = 0 := by
    calc
      _ = (t % p + (p - t % p)) % p := by simp [Nat.add_mod]
      _ = 0 := by rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ hp)), Nat.mod_self]
  have hback : iter f y (p - t % p) = x := by
    rw [← ht, ← iter_add, iter_mod_period f x p he, hmod]
    rfl
  have hge := hy (p - t % p)
  rw [hback] at hge
  exact Fin.ext (Nat.le_antisymm hle hge)

theorem canon3_exists (x : State3) : ∃ t, t < 18 ∧ Canon3 (iter next3 x t) := by
  obtain ⟨t, ht, hc⟩ := canonical_phase_exists next3 x 18 (by decide) (order3_certificate x)
  exact ⟨t, ht, fun s => hc s.val⟩

theorem canon4_exists (x : State4) (hx : Class4 x) : ∃ t, t < 24 ∧ Canon4 (iter next4 x t) := by
  obtain ⟨t, ht, hc⟩ := canonical_phase_exists next4 x 24 (by decide)
    (order4_certificate x hx.1)
  exact ⟨t, ht, fun s => hc s.val⟩

theorem canon3_unique (x y : State3) (hx : Canon3 x) (hy : Canon3 y)
    (hxy : ∃ t, iter next3 x t = y) : x = y :=
  canonical_phase_unique next3 x y 18 (by decide) (order3_certificate x)
    ((finite_canonical_iff next3 x 18 (by decide) (order3_certificate x)).mp hx)
    ((finite_canonical_iff next3 y 18 (by decide) (order3_certificate y)).mp hy) hxy

theorem canon4_unique (x y : State4) (hxc : Class4 x) (hyc : Class4 y)
    (hx : Canon4 x) (hy : Canon4 y) (hxy : ∃ t, iter next4 x t = y) : x = y :=
  canonical_phase_unique next4 x y 24 (by decide) (order4_certificate x hxc.1)
    ((finite_canonical_iff next4 x 24 (by decide) (order4_certificate x hxc.1)).mp hx)
    ((finite_canonical_iff next4 y 24 (by decide) (order4_certificate y hyc.1)).mp hy) hxy

#print axioms canon3_exists
#print axioms canon3_unique
#print axioms canon4_exists
#print axioms canon4_unique

end PaperForcedOverflow

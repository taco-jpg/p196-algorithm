import P196.Periodic.AffineReturns.LeastCyclePeriods.Lcm

/-! Exact cycle lengths and their least global common period. Transient
vertices contribute one to the lcm and impose no return constraint. -/

namespace PaperLeastCyclePeriods

open PaperAffineDynamics PaperPermutationReturns

def OnCycle {r : Nat} (f : Fin r → Fin r) (i : Fin r) : Prop :=
  ∃ p, 0 < p ∧ iter f i p = i

theorem least_cycle_exists {r : Nat} (f : Fin r → Fin r) (i : Fin r)
    (hi : OnCycle f i) : ∃ ell, CycleLength f i ell := by
  have hleast : ∀ p, 0 < p → iter f i p = i → ∃ ell, CycleLength f i ell := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
      intro hp he
      by_cases hs : ∃ k, 0 < k ∧ k < p ∧ iter f i k = i
      · obtain ⟨k, hk0, hkp, hk⟩ := hs
        exact ih k hkp hk0 hk
      · refine ⟨p, hp, he, ?_⟩
        intro k hk0 hkp hk
        exact hs ⟨k, hk0, hkp, hk⟩
  obtain ⟨p, hp, he⟩ := hi
  exact hleast p hp he

theorem cycle_length_unique {r : Nat} (f : Fin r → Fin r) (i : Fin r) (a b : Nat)
    (ha : CycleLength f i a) (hb : CycleLength f i b) : a = b :=
  Nat.dvd_antisymm (cycle_length_dvd f i a b ha hb.2.1)
    (cycle_length_dvd f i b a hb ha.2.1)

noncomputable def cycleLength {r : Nat} (f : Fin r → Fin r) (i : Fin r) : Nat := by
  classical
  exact if hi : OnCycle f i then Classical.choose (least_cycle_exists f i hi) else 1

theorem cycleLength_spec {r : Nat} (f : Fin r → Fin r) (i : Fin r)
    (hi : OnCycle f i) : CycleLength f i (cycleLength f i) := by
  unfold cycleLength
  rw [dif_pos hi]
  exact Classical.choose_spec (least_cycle_exists f i hi)

theorem cycleLength_transient {r : Nat} (f : Fin r → Fin r) (i : Fin r)
    (hi : ¬ OnCycle f i) : cycleLength f i = 1 := by
  unfold cycleLength
  rw [dif_neg hi]

theorem cycleLength_positive {r : Nat} (f : Fin r → Fin r) (i : Fin r) :
    0 < cycleLength f i := by
  by_cases hi : OnCycle f i
  · exact (cycleLength_spec f i hi).1
  · rw [cycleLength_transient f i hi]
    decide

theorem cycleLength_eq {r : Nat} (f : Fin r → Fin r) (i : Fin r) (ell : Nat)
    (hc : CycleLength f i ell) : cycleLength f i = ell :=
  cycle_length_unique f i _ ell (cycleLength_spec f i ⟨ell, hc.1, hc.2.1⟩) hc

theorem cycleLength_dvd_iff {r : Nat} (f : Fin r → Fin r) (i : Fin r)
    (hi : OnCycle f i) (p : Nat) : cycleLength f i ∣ p ↔ iter f i p = i := by
  constructor
  · rintro ⟨k, rfl⟩
    exact iter_period_mul f i (cycleLength f i) k (cycleLength_spec f i hi).2.1
  · intro hp
    exact cycle_length_dvd f i (cycleLength f i) p (cycleLength_spec f i hi) hp

noncomputable def cycleEntry {r : Nat} (f : Fin r → Fin r) (i : Nat) : Nat :=
  if hi : i < r then cycleLength f ⟨i, hi⟩ else 1

noncomputable def globalPeriod {r : Nat} (f : Fin r → Fin r) : Nat :=
  prefixLcm (cycleEntry f) r

theorem globalPeriod_positive {r : Nat} (f : Fin r → Fin r) : 0 < globalPeriod f := by
  apply prefixLcm_positive
  intro i hi
  simp only [cycleEntry, dif_pos hi]
  exact cycleLength_positive f _

/-- This is the universal property of the lcm of the directed cycle lengths,
not a product of arbitrarily chosen periods. It also includes period zero. -/
theorem globalPeriod_dvd_iff {r : Nat} (f : Fin r → Fin r) (p : Nat) :
    globalPeriod f ∣ p ↔ ∀ i : Fin r, OnCycle f i → iter f i p = i := by
  constructor
  · intro h i hi
    have hd := (prefixLcm_dvd_iff (cycleEntry f) r p).mp h i.val i.isLt
    have he : cycleEntry f i.val = cycleLength f i := by simp [cycleEntry, i.isLt]
    rw [he] at hd
    exact (cycleLength_dvd_iff f i hi p).mp hd
  · intro h
    apply (prefixLcm_dvd_iff (cycleEntry f) r p).mpr
    intro i hi
    simp only [cycleEntry, dif_pos hi]
    by_cases hc : OnCycle f ⟨i, hi⟩
    · exact (cycleLength_dvd_iff f _ hc p).mpr (h _ hc)
    · rw [cycleLength_transient f _ hc]
      exact Nat.one_dvd p

theorem globalPeriod_spec {r : Nat} (f : Fin r → Fin r) (i : Fin r)
    (hi : OnCycle f i) : iter f i (globalPeriod f) = i :=
  (globalPeriod_dvd_iff f _).mp (Nat.dvd_refl _) i hi

theorem globalPeriod_least {r : Nat} (f : Fin r → Fin r) (p : Nat) (hp : 0 < p)
    (h : ∀ i : Fin r, OnCycle f i → iter f i p = i) : globalPeriod f ≤ p :=
  Nat.le_of_dvd hp ((globalPeriod_dvd_iff f p).mpr h)

theorem globalPeriod_cycles_iff {r : Nat} (f : Fin r → Fin r) (p : Nat) :
    globalPeriod f ∣ p ↔ ∀ i : Fin r, ∀ ell, CycleLength f i ell → ell ∣ p := by
  constructor
  · intro h i ell hc
    exact cycle_length_dvd f i ell p hc
      ((globalPeriod_dvd_iff f p).mp h i ⟨ell, hc.1, hc.2.1⟩)
  · intro h
    apply (globalPeriod_dvd_iff f p).mpr
    intro i hi
    exact (cycleLength_dvd_iff f i hi p).mp (h i _ (cycleLength_spec f i hi))

#print axioms cycleLength_spec
#print axioms globalPeriod_positive
#print axioms globalPeriod_dvd_iff
#print axioms globalPeriod_least
#print axioms globalPeriod_cycles_iff

end PaperLeastCyclePeriods

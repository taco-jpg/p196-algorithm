import P196.Periodic.AffineReturns.LeastCyclePeriods.Cycles
import P196.Periodic.AffineReturns.AffineDynamics.Ordinary

/-! REPORT_215 Section 6: the literal lcm of directed-cycle lengths is the
least eventual period of the actual matrix powers, with the stated drift. -/

namespace PaperLeastCyclePeriods.Conserved

open PaperAffineRuns PaperAffineDynamics

variable {r : Nat} (G : ConservedGraph r)

noncomputable def leastPeriod : Nat := globalPeriod G.next

theorem leastPeriod_positive : 0 < leastPeriod G := globalPeriod_positive G.next

theorem leastPeriod_dvd_iff (p : Nat) :
    leastPeriod G ∣ p ↔ ∀ i : Fin r, G.Cyclic i → iter G.next i p = i :=
  globalPeriod_dvd_iff G.next p

theorem leastPeriod_spec (i : Fin r) (hi : G.Cyclic i) :
    iter G.next i (leastPeriod G) = i := globalPeriod_spec G.next i hi

theorem leastPeriod_dvd_common : leastPeriod G ∣ G.commonPeriod :=
  (leastPeriod_dvd_iff G _).mpr G.commonPeriod_spec

theorem cyclic_iter_injective (i j : Fin r) (hi : G.Cyclic i) (hj : G.Cyclic j)
    (n : Nat) (he : iter G.next i n = iter G.next j n) : i = j := by
  induction n with
  | zero => exact he
  | succ n ih =>
    exact ih (G.cyclic_next_injective _ _ (G.cyclic_iter i hi n) (G.cyclic_iter j hj n) he)

/-- Even an equality of powers before the universal transient cutoff forces
a true period on every cycle, as seen from its exact unit matrix columns. -/
theorem power_equality_forces_cycles (t p : Nat)
    (he : ∀ i j : Fin r, G.power (t + p) i.val j.val = G.power t i.val j.val)
    (j : Fin r) (hj : G.Cyclic j) : iter G.next j p = j := by
  let i := iter G.next j t
  have hm := he i j
  rw [G.cyclic_power_column (t + p) i j hj, G.cyclic_power_column t i j hj] at hm
  rw [if_pos (show i = iter G.next j t from rfl)] at hm
  have hsame : i = iter G.next j (t + p) := by
    by_cases hh : i = iter G.next j (t + p)
    · exact hh
    · rw [if_neg hh] at hm
      contradiction
  have hc : iter G.next (iter G.next j p) t = iter G.next j t := by
    rw [← iter_add, Nat.add_comm p t]
    exact hsame.symm
  exact cyclic_iter_injective G _ j (G.cyclic_iter j hj p) hj t hc

/-- Exact least-period classification at every time past the source's
dimension cutoff. Both directions refer to the defined matrix powers. -/
theorem power_period_iff (t : Nat) (ht : r ≤ t) (p : Nat) :
    (∀ i j : Fin r, G.power (t + p) i.val j.val = G.power t i.val j.val) ↔
      leastPeriod G ∣ p := by
  constructor
  · intro he
    exact (leastPeriod_dvd_iff G p).mpr (power_equality_forces_cycles G t p he)
  · intro hd
    exact G.power_periodic p ((leastPeriod_dvd_iff G p).mp hd) t ht

theorem eventual_power_period_iff (p : Nat) :
    (∃ u, ∀ t, u ≤ t → ∀ i j : Fin r,
      G.power (t + p) i.val j.val = G.power t i.val j.val) ↔ leastPeriod G ∣ p := by
  constructor
  · rintro ⟨u, hu⟩
    exact (leastPeriod_dvd_iff G p).mpr
      (power_equality_forces_cycles G u p (hu u (Nat.le_refl _)))
  · intro hp
    exact ⟨r, fun t ht => (power_period_iff G t ht p).mpr hp⟩

theorem least_eventual_power_period :
    0 < leastPeriod G ∧
      (∀ t, r ≤ t → ∀ i j : Fin r,
        G.power (t + leastPeriod G) i.val j.val = G.power t i.val j.val) ∧
      ∀ p, 0 < p → (∃ u, ∀ t, u ≤ t → ∀ i j : Fin r,
        G.power (t + p) i.val j.val = G.power t i.val j.val) → leastPeriod G ≤ p := by
  refine ⟨leastPeriod_positive G, ?_, ?_⟩
  · intro t ht
    exact (power_period_iff G t ht _).mpr (Nat.dvd_refl _)
  · intro p hp he
    exact Nat.le_of_dvd hp ((eventual_power_period_iff G p).mp he)

/-- Source equation (35) with the derived least cycle period. The general
matrix drift includes all transient forcing through its actual powers. -/
theorem least_period_phase_formula (b x : Nat → Int) (s n : Nat) (i : Fin r) :
    affineOrbit r G.matrix b x (r + s + leastPeriod G * n) i.val =
      affineOrbit r G.matrix b x (r + s) i.val +
        (n : Int) * G.drift b (leastPeriod G) i.val :=
  G.affine_residue_formula (leastPeriod G) (leastPeriod_spec G) b x s n i

/-- Source equation (36), with no supplied period or power recurrence. -/
theorem least_period_guard_iff (b x : Nat → Int) (k : Nat)
    (M : Nat → Nat → Int) (threshold : Nat → Int) :
    (∀ t, Guard r k M threshold (affineOrbit r G.matrix b x t)) ↔
      (∀ t, t < r + leastPeriod G → Guard r k M threshold (affineOrbit r G.matrix b x t)) ∧
      (∀ j, j < k → 0 ≤ dot r (M j) (G.drift b (leastPeriod G))) :=
  G.affine_finite_guard_iff (leastPeriod G) (leastPeriod_positive G)
    (leastPeriod_spec G) b x k M threshold

#print axioms leastPeriod_dvd_iff
#print axioms power_equality_forces_cycles
#print axioms power_period_iff
#print axioms eventual_power_period_iff
#print axioms least_eventual_power_period
#print axioms least_period_phase_formula
#print axioms least_period_guard_iff

end PaperLeastCyclePeriods.Conserved

import P196.Periodic.AffineReturns.LeastCyclePeriods.Cycles
import P196.Periodic.AffineReturns.PermutationReturns.Ordinary

/-! REPORT_205 C.1 with the actual least permutation order, rather than a
supplied or arbitrarily enlarged common period. -/

namespace PaperLeastCyclePeriods.Permutation

open PaperAffineRuns PaperAffineDynamics PaperPermutationReturns MovingCorridorFlux

variable {r : Nat} {A : Nat → Nat → Int} (P : PermutationData r A)

noncomputable def leastOrder : Nat := globalPeriod P.permutation

theorem every_vertex_cyclic (i : Fin r) : OnCycle P.permutation i :=
  point_period P.permutation P.injective i

theorem leastOrder_positive : 0 < leastOrder P := globalPeriod_positive P.permutation

theorem leastOrder_dvd_iff (p : Nat) :
    leastOrder P ∣ p ↔ ∀ i, iter P.permutation i p = i := by
  constructor
  · intro h i
    exact (globalPeriod_dvd_iff P.permutation p).mp h i (every_vertex_cyclic P i)
  · intro h
    exact (globalPeriod_dvd_iff P.permutation p).mpr (fun i _ => h i)

theorem leastOrder_spec (i : Fin r) : iter P.permutation i (leastOrder P) = i :=
  (leastOrder_dvd_iff P _).mp (Nat.dvd_refl _) i

theorem leastOrder_dvd_common : leastOrder P ∣ commonOrder P.permutation P.injective :=
  (leastOrder_dvd_iff P _).mpr (commonOrder_spec P.permutation P.injective).2

theorem least_order :
    0 < leastOrder P ∧ (∀ i, iter P.permutation i (leastOrder P) = i) ∧
      ∀ p, 0 < p → (∀ i, iter P.permutation i p = i) → leastOrder P ≤ p := by
  exact ⟨leastOrder_positive P, leastOrder_spec P,
    fun p hp h => Nat.le_of_dvd hp ((leastOrder_dvd_iff P p).mpr h)⟩

theorem zero_offset (t : Nat) (i : Fin r) : P.offset (fun _ => 0) t i = 0 := by
  apply sum_zero
  intro s hs
  rfl

/-- The lcm is the true order of the original linear matrix action on all
vectors. A special vector may have a smaller return time. -/
theorem linear_return_iff (p : Nat) :
    (∀ x : Nat → Int, ∀ i : Fin r, affineOrbit r A (fun _ => 0) x p i.val = x i.val) ↔
      leastOrder P ∣ p := by
  constructor
  · intro h
    apply (leastOrder_dvd_iff P p).mpr
    intro i
    let x : Nat → Int := fun j => if j = i.val then 1 else 0
    have he := h x i
    rw [P.affine_formula, zero_offset, Int.add_zero] at he
    have hv : (iter P.permutation i p).val = i.val := by
      by_cases hh : (iter P.permutation i p).val = i.val
      · exact hh
      · simp only [x, if_neg hh, if_pos rfl] at he
        contradiction
    exact Fin.ext hv
  · intro h x i
    rw [P.affine_formula, zero_offset, Int.add_zero, (leastOrder_dvd_iff P p).mp h i]

/-- Equation (C2), with the least global order derived from the actual
permutation and exact original-offset sums. -/
theorem least_order_phase_formula (b x : Nat → Int) (s n : Nat) (i : Fin r) :
    affineOrbit r A b x (leastOrder P * n + s) i.val =
      x (iter P.permutation i s).val + P.offset b s i +
        (n : Int) * P.drift b (leastOrder P) i.val :=
  P.phase_formula b x (leastOrder P) (leastOrder_spec P) s n i

theorem least_order_drift_invariant (b : Nat → Int) (i : Fin r) :
    dot r (A i.val) (P.drift b (leastOrder P)) = P.drift b (leastOrder P) i.val :=
  P.matrix_drift_invariant b (leastOrder P) (leastOrder_spec P) i

theorem least_order_cycle_drift (b : Nat → Int) (i : Fin r) :
    P.drift b (leastOrder P) i.val =
      ((leastOrder P / cycleLength P.permutation i : Nat) : Int) *
        P.offset b (cycleLength P.permutation i) i :=
  P.cycle_drift_formula b (leastOrder P) (leastOrder_spec P) i _
    (cycleLength_spec P.permutation i (every_vertex_cyclic P i))

/-- Equation (C3) requires exactly the first least-order phases, with no
transient prefix and no supplied period. Guard coefficients may be signed. -/
theorem least_order_guard_iff (b x : Nat → Int) (k : Nat)
    (M : Nat → Nat → Int) (threshold : Nat → Int) :
    (∀ t, Guard r k M threshold (affineOrbit r A b x t)) ↔
      (∀ t, t < leastOrder P → Guard r k M threshold (affineOrbit r A b x t)) ∧
      (∀ j, j < k → 0 ≤ dot r (M j) (P.drift b (leastOrder P))) :=
  P.finite_guard_iff b x (leastOrder P) (leastOrder_positive P)
    (leastOrder_spec P) k M threshold

#print axioms leastOrder_dvd_iff
#print axioms least_order
#print axioms linear_return_iff
#print axioms least_order_phase_formula
#print axioms least_order_drift_invariant
#print axioms least_order_cycle_drift
#print axioms least_order_guard_iff

end PaperLeastCyclePeriods.Permutation

import P196.Periodic.AffineReturns.LeastCyclePeriods.Conserved
import P196.Periodic.AffineReturns.LeastCyclePeriods.Permutation

/-! Actual ordinary template returns with the least derived cycle period.
The exact template and the local safety obligations remain explicit. -/

namespace PaperLeastCyclePeriods

open PaperAffineRuns PaperAffineDynamics PaperPermutationReturns

theorem ordinary_matrix_least_period
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) :
    let G := ordinaryGraph h
    0 < Conserved.leastPeriod G ∧ ∀ p,
      (∃ u, ∀ t, u ≤ t → ∀ i j : Fin r,
        G.power (t + p) i.val j.val = G.power t i.val j.val) ↔
      Conserved.leastPeriod G ∣ p :=
  ⟨Conserved.leastPeriod_positive (ordinaryGraph h),
    Conserved.eventual_power_period_iff (ordinaryGraph h)⟩

/-- Exact source guard test at r plus the least cycle lcm. Matrix
conservation is obtained from the ordinary return's independent widths. -/
theorem ordinary_least_guard_iff
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (x : Nat → Int)
    (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int) :
    let G := ordinaryGraph h
    (∀ t, Guard r k M threshold (affineOrbit r A b x t)) ↔
      (∀ t, t < r + Conserved.leastPeriod G → Guard r k M threshold (affineOrbit r A b x t)) ∧
      (∀ j, j < k → 0 ≤ dot r (M j) (G.drift b (Conserved.leastPeriod G))) :=
  Conserved.least_period_guard_iff (ordinaryGraph h) b x k M threshold

theorem ordinary_least_guard_certificate
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (x : Nat → Int)
    (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int)
    (hvalid : ∀ y, Guard r k M threshold y → Orthant r N y)
    (hfinite : ∀ t, t < r + Conserved.leastPeriod (ordinaryGraph h) →
      Guard r k M threshold (affineOrbit r A b x t))
    (hdrift : ∀ j, j < k → 0 ≤ dot r (M j)
      ((ordinaryGraph h).drift b (Conserved.leastPeriod (ordinaryGraph h)))) :
    ∀ t, Guard r k M threshold (affineOrbit r A b x t) ∧
      seed (affineOrbit r A b x t) = Lychrel196.orbit (seed x) (m * t) := by
  have hall := (ordinary_least_guard_iff h x k M threshold).mpr ⟨hfinite, hdrift⟩
  intro t
  exact ⟨hall t, h.numeric_iterations x (fun s => hvalid _ (hall s)) t⟩

theorem ordinary_least_guard_all_steps
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (hm : 0 < m) (x : Nat → Int)
    (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int)
    (hvalid : ∀ y, Guard r k M threshold y → Orthant r N y)
    (hfinite : ∀ t, t < r + Conserved.leastPeriod (ordinaryGraph h) →
      Guard r k M threshold (affineOrbit r A b x t))
    (hdrift : ∀ j, j < k → 0 ≤ dot r (M j)
      ((ordinaryGraph h).drift b (Conserved.leastPeriod (ordinaryGraph h))))
    (Safe : Nat → Prop)
    (hlocal : ∀ y, Guard r k M threshold y →
      ∀ s, s < m → Safe (Lychrel196.orbit (seed y) s)) :
    ∀ t, Safe (Lychrel196.orbit (seed x) t) := by
  intro t
  obtain ⟨hg, he⟩ := ordinary_least_guard_certificate h x k M threshold
    hvalid hfinite hdrift (t / m)
  have hs := hlocal _ hg (t % m) (Nat.mod_lt t hm)
  rw [he, ← LychrelCertificates.orbit_add,
    Nat.add_comm (m * (t / m)) (t % m), Nat.mod_add_div] at hs
  exact hs

/-- When every independent run is unbounded, the ordinary width theorem
derives the permutation and this guard test uses its least order from time zero. -/
theorem ordinary_unbounded_least_guard_iff
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (x : Nat → Int)
    (hu : AllUnbounded r (affineOrbit r A b x))
    (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int) :
    let P := fromMatrix (h.unbounded_iterations_permutation x hu)
    (∀ t, Guard r k M threshold (affineOrbit r A b x t)) ↔
      (∀ t, t < Permutation.leastOrder P → Guard r k M threshold (affineOrbit r A b x t)) ∧
      (∀ j, j < k → 0 ≤ dot r (M j) (P.drift b (Permutation.leastOrder P))) :=
  Permutation.least_order_guard_iff (fromMatrix (h.unbounded_iterations_permutation x hu))
    b x k M threshold

theorem permutation_least_guard_certificate
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (P : PermutationData r A) (x : Nat → Int)
    (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int)
    (hvalid : ∀ y, Guard r k M threshold y → Orthant r N y)
    (hfinite : ∀ t, t < Permutation.leastOrder P → Guard r k M threshold (affineOrbit r A b x t))
    (hdrift : ∀ j, j < k → 0 ≤ dot r (M j) (P.drift b (Permutation.leastOrder P))) :
    ∀ t, Guard r k M threshold (affineOrbit r A b x t) ∧
      seed (affineOrbit r A b x t) = Lychrel196.orbit (seed x) (m * t) :=
  PaperPermutationReturns.ordinary_finite_guard_certificate h P x (Permutation.leastOrder P)
    (Permutation.leastOrder_positive P) (Permutation.leastOrder_spec P)
    k M threshold hvalid hfinite hdrift

theorem permutation_least_guard_all_steps
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (P : PermutationData r A)
    (hm : 0 < m) (x : Nat → Int) (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int)
    (hvalid : ∀ y, Guard r k M threshold y → Orthant r N y)
    (hfinite : ∀ t, t < Permutation.leastOrder P → Guard r k M threshold (affineOrbit r A b x t))
    (hdrift : ∀ j, j < k → 0 ≤ dot r (M j) (P.drift b (Permutation.leastOrder P)))
    (Safe : Nat → Prop)
    (hlocal : ∀ y, Guard r k M threshold y →
      ∀ s, s < m → Safe (Lychrel196.orbit (seed y) s)) :
    ∀ t, Safe (Lychrel196.orbit (seed x) t) :=
  PaperPermutationReturns.ordinary_finite_guard_all_steps h P hm x (Permutation.leastOrder P)
    (Permutation.leastOrder_positive P) (Permutation.leastOrder_spec P)
    k M threshold hvalid hfinite hdrift Safe hlocal

#print axioms ordinary_matrix_least_period
#print axioms ordinary_least_guard_iff
#print axioms ordinary_least_guard_certificate
#print axioms ordinary_least_guard_all_steps
#print axioms ordinary_unbounded_least_guard_iff
#print axioms permutation_least_guard_certificate
#print axioms permutation_least_guard_all_steps

end PaperLeastCyclePeriods

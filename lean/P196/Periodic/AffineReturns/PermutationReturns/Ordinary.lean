import P196.Periodic.AffineReturns.PermutationReturns.Cycles

/-! Actual ordinary return and intermediate-step consequences of finite
permutation guard data. The template and local safety proof remain explicit. -/

namespace PaperPermutationReturns

open PaperAffineRuns PaperAffineDynamics

/-- For an actual ordinary uniform return whose independent coordinates
are unbounded, the matrix permutation and its positive period are derived. -/
theorem ordinary_unbounded_guard_iff
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (x : Nat → Int)
    (hu : AllUnbounded r (affineOrbit r A b x))
    (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int) :
    let P := fromMatrix (h.unbounded_iterations_permutation x hu)
    let p := commonOrder P.permutation P.injective
    (∀ t, Guard r k M threshold (affineOrbit r A b x t)) ↔
      (∀ t, t < p → Guard r k M threshold (affineOrbit r A b x t)) ∧
      (∀ j, j < k → 0 ≤ dot r (M j) (P.drift b p)) :=
  (fromMatrix (h.unbounded_iterations_permutation x hu)).derived_guard_iff
    b x k M threshold

/-- For any supplied exact permutation return, the finite phase tests
recover all returned ordinary numeric states, without a future guard premise. -/
theorem ordinary_finite_guard_certificate
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (P : PermutationData r A)
    (x : Nat → Int) (p : Nat) (hp0 : 0 < p)
    (hp : ∀ i, iter P.permutation i p = i)
    (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int)
    (hvalid : ∀ y, Guard r k M threshold y → Orthant r N y)
    (hfinite : ∀ t, t < p → Guard r k M threshold (affineOrbit r A b x t))
    (hdrift : ∀ j, j < k → 0 ≤ dot r (M j) (P.drift b p)) :
    ∀ t, Guard r k M threshold (affineOrbit r A b x t) ∧
      seed (affineOrbit r A b x t) = Lychrel196.orbit (seed x) (m*t) := by
  have hall := (P.finite_guard_iff b x p hp0 hp k M threshold).2 ⟨hfinite,hdrift⟩
  intro t
  exact ⟨hall t,h.numeric_iterations x (fun s => hvalid _ (hall s)) t⟩

/-- The source's intermediate-step obligation is preserved: a proved
local property for every step of each guarded block extends to all ordinary
times. No palindrome-avoidance property or template instance is assumed built in. -/
theorem ordinary_finite_guard_all_steps
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (P : PermutationData r A)
    (hm : 0 < m) (x : Nat → Int) (p : Nat) (hp0 : 0 < p)
    (hp : ∀ i, iter P.permutation i p = i)
    (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int)
    (hvalid : ∀ y, Guard r k M threshold y → Orthant r N y)
    (hfinite : ∀ t, t < p → Guard r k M threshold (affineOrbit r A b x t))
    (hdrift : ∀ j, j < k → 0 ≤ dot r (M j) (P.drift b p))
    (Safe : Nat → Prop)
    (hlocal : ∀ y, Guard r k M threshold y →
      ∀ s, s < m → Safe (Lychrel196.orbit (seed y) s)) :
    ∀ t, Safe (Lychrel196.orbit (seed x) t) := by
  intro t
  obtain ⟨hg,he⟩ := ordinary_finite_guard_certificate h P x p hp0 hp
    k M threshold hvalid hfinite hdrift (t/m)
  have hs := hlocal _ hg (t%m) (Nat.mod_lt t hm)
  rw [he,← LychrelCertificates.orbit_add,
    Nat.add_comm (m*(t/m)) (t%m),Nat.mod_add_div] at hs
  exact hs

#print axioms commonOrder_spec
#print axioms PermutationData.affine_formula
#print axioms PermutationData.matrix_drift_invariant
#print axioms PermutationData.affine_stride
#print axioms PermutationData.phase_formula
#print axioms PermutationData.finite_guard_iff
#print axioms PermutationData.derived_guard_iff
#print axioms stride_growth_iff
#print axioms negative_stride_eventually_below
#print axioms PermutationData.coordinate_growth_iff
#print axioms PermutationData.all_coordinates_growth_iff
#print axioms cycle_length_dvd
#print axioms PermutationData.cycle_length_exists
#print axioms PermutationData.cycle_positions_distinct
#print axioms PermutationData.coordinate_cycle_stride
#print axioms PermutationData.cycle_drift_formula
#print axioms PermutationData.coordinate_cycle_growth_iff
#print axioms PermutationData.zero_cycle_periodic
#print axioms PermutationData.negative_cycle_hits_negative
#print axioms PermutationData.negative_cycle_eventually_below
#print axioms PermutationData.all_cycles_growth_iff
#print axioms ordinary_unbounded_guard_iff
#print axioms ordinary_finite_guard_certificate
#print axioms ordinary_finite_guard_all_steps

end PaperPermutationReturns

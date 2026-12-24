import P196.Periodic.AffineReturns.AffineDynamics.Orbit
import P196.Periodic.AffineReturns.AffineDynamics.Controls
import P196.Periodic.AffineReturns.AffineDynamics.TransientControl

/-! The graph and finite guard criterion for actual ordinary uniform template returns. -/

namespace PaperAffineDynamics

open PaperAffineRuns

def ordinaryGraph {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) : ConservedGraph r :=
  ⟨w,A,h.weights,h.nonnegative,h.conservation⟩

/-- The general graph/power theorem applied to a genuine ordinary
uniform return. Its matrix conservation was derived from decimal width. -/
theorem ordinary_return_matrix_periodicity
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) :
    let G := ordinaryGraph h
    0 < G.commonPeriod ∧ ∀ t, r ≤ t → ∀ i j : Fin r,
      G.power (t+G.commonPeriod) i.val j.val = G.power t i.val j.val :=
  ⟨(ordinaryGraph h).commonPeriod_positive,(ordinaryGraph h).common_power_periodic⟩

/-- Complete finite guard iff for the original ordinary return family,
without an assumed matrix period or an assumed affine stride. -/
theorem ordinary_return_guard_iff
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (x : Nat → Int)
    (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int) :
    let G := ordinaryGraph h
    (∀ t, Guard r k M threshold (affineOrbit r A b x t)) ↔
      (∀ t, t < r+G.commonPeriod → Guard r k M threshold (affineOrbit r A b x t)) ∧
      (∀ j, j < k → 0 ≤ dot r (M j) (G.drift b G.commonPeriod)) :=
  (ordinaryGraph h).derived_finite_guard_iff b x k M threshold

/-- Finite certified guard data gives every returned ordinary numeric
state. The guard-to-orthant premise expresses the stated validity domain
of the supplied exact return; it does not assume any future orbit. -/
theorem ordinary_finite_guard_certificate
    {r m : Nat} {A : Nat → Nat → Int} {b w N : Nat → Int}
    {B : Int} {seed : (Nat → Int) → Nat}
    (h : UniformReturn r m A b w N B seed) (x : Nat → Int)
    (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int)
    (hvalid : ∀ y, Guard r k M threshold y → Orthant r N y)
    (hfinite : ∀ t, t < r+(ordinaryGraph h).commonPeriod →
      Guard r k M threshold (affineOrbit r A b x t))
    (hdrift : ∀ j, j < k →
      0 ≤ dot r (M j) ((ordinaryGraph h).drift b (ordinaryGraph h).commonPeriod)) :
    ∀ t, Guard r k M threshold (affineOrbit r A b x t) ∧
      seed (affineOrbit r A b x t) = Lychrel196.orbit (seed x) (m*t) := by
  have hall := (ordinary_return_guard_iff h x k M threshold).2 ⟨hfinite,hdrift⟩
  intro t
  exact ⟨hall t,h.numeric_iterations x (fun s => hvalid _ (hall s)) t⟩

#print axioms ConservedGraph.edge_weight_le
#print axioms ConservedGraph.equal_weight_column
#print axioms ConservedGraph.cyclic_iff_closed_walk
#print axioms ConservedGraph.cyclic_column
#print axioms ConservedGraph.cyclic_next_injective
#print axioms ConservedGraph.cyclic_next_surjective
#print axioms ConservedGraph.cyclic_edge_closed
#print axioms ConservedGraph.long_walk_terminal_cyclic
#print axioms ConservedGraph.commonPeriod_positive
#print axioms ConservedGraph.commonPeriod_spec
#print axioms ConservedGraph.power_support
#print axioms ConservedGraph.transient_power_zero
#print axioms ConservedGraph.power_period_at_dimension
#print axioms ConservedGraph.power_periodic
#print axioms ConservedGraph.common_power_periodic
#print axioms ConservedGraph.affine_orbit_formula
#print axioms ConservedGraph.affine_stride
#print axioms ConservedGraph.affine_residue_formula
#print axioms ConservedGraph.affine_finite_guard_iff
#print axioms ConservedGraph.derived_finite_guard_iff
#print axioms ConservedGraph.transient_coordinate_constant
#print axioms ordinary_return_matrix_periodicity
#print axioms ordinary_return_guard_iff
#print axioms ordinary_finite_guard_certificate

end PaperAffineDynamics

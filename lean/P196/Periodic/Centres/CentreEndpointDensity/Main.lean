import P196.Periodic.Centres.CentreEndpointDensity.Strict
import P196.Periodic.Centres.CentreEndpointDensity.Upper

/-! Strict ordinary overflow-density bounds for literal central 3/6 cycles.
The existing half-density obstruction and attributed quarter-clock invariant
are connected to the unchanged endpoint graph through computed decimal words. -/
namespace CentreEndpointDensity
open PaperCentreEndpoints

/-- The actual overflow count of every literal 3/6 endpoint cycle lies
strictly between one quarter and one half of its temporal period. -/
theorem cycle36_density_window (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s)
    (hd : (s 0).digit = 3 ∨ (s 0).digit = 6) :
    2 * growth K p s p < p ∧ p < 4 * growth K p s p :=
  ⟨cycle36_strict_density K p s hK hc hd,
    cycle36_strict_upper_density K p s hK hc hd⟩

/-- The even temporal period yields the corresponding integral margins. -/
theorem cycle36_integral_window (K p : Nat) (s : Nat → State)
    (hK : 1 ≤ K) (hc : Cycle K p s)
    (hd : (s 0).digit = 3 ∨ (s 0).digit = 6) :
    2 * (growth K p s p + 1) ≤ p ∧ p + 2 ≤ 4 * growth K p s p :=
  ⟨cycle36_integral_density K p s hK hc hd,
    cycle36_integral_upper_density K p s hK hc hd⟩

end CentreEndpointDensity

#print axioms CentreEndpointDensity.cycle_width_budget
#print axioms CentreEndpointDensity.iterated_columns
#print axioms CentreEndpointDensity.iterated_clock
#print axioms CentreEndpointDensity.rotate_cycle
#print axioms CentreEndpointDensity.cycle36_phase_pairs
#print axioms CentreEndpointDensity.cycle36_period_even
#print axioms CentreEndpointDensity.iterated_prefix
#print axioms CentreEndpointDensity.saturated_clock_profile
#print axioms CentreEndpointDensity.saturated_shifted_clock
#print axioms CentreEndpointDensity.saturated36_impossible
#print axioms CentreEndpointDensity.cycle36_strict_density
#print axioms CentreEndpointDensity.cycle36_integral_density
#print axioms CentreEndpointDensity.quarter_shifted_clock
#print axioms CentreEndpointDensity.UpperCore.finite_inverse_base
#print axioms CentreEndpointDensity.UpperCore.predecessor_closed
#print axioms CentreEndpointDensity.UpperCore.spatial_exclusion
#print axioms CentreEndpointDensity.UpperPhysical.four_steps
#print axioms CentreEndpointDensity.UpperPhysical.uniform_two_cycle_exclusion
#print axioms CentreEndpointDensity.UpperActual.cut_step
#print axioms CentreEndpointDensity.UpperActual.word_center_cut
#print axioms CentreEndpointDensity.UpperActual.cycle_column
#print axioms CentreEndpointDensity.UpperActual.cycle_column_bounded
#print axioms CentreEndpointDensity.UpperActual.cycle_column_period
#print axioms CentreEndpointDensity.UpperActual.cycle_cut_valid
#print axioms CentreEndpointDensity.UpperActual.cycle_cut_root
#print axioms CentreEndpointDensity.UpperActual.cycle_cut_step
#print axioms CentreEndpointDensity.UpperActual.cycle_center_cut
#print axioms CentreEndpointDensity.quarter36_impossible
#print axioms CentreEndpointDensity.cycle36_strict_upper_density
#print axioms CentreEndpointDensity.cycle36_integral_upper_density
#print axioms CentreEndpointDensity.cycle36_density_window
#print axioms CentreEndpointDensity.cycle36_integral_window

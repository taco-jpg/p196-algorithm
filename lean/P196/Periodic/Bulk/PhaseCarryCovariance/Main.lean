import P196.Periodic.Bulk.PhaseCarryCovariance.Arithmetic
import P196.Periodic.Bulk.PhaseCarryCovariance.FiniteParameters
import P196.Periodic.Bulk.PhaseCarryCovariance.Specializations

/-! Complete all-modulus classifications for the three published rec2
cyclic-bulk ansatzes. Public hypotheses quantify only actual cyclic
carries on every valid reference/single-site input. No finite matrix
premise, adjacent-pair test, or modulus cutoff is assumed. -/

namespace PaperPhaseCarryCovariance

open PaperBulkLinearCharges

theorem actual_covariance_modulus (M : Nat) (x : Nat → Int)
    (hx : Cong M (x 0) 1) (h : SingleCovariance M (phaseWeights x)) : M ∣ 99 := by
  obtain ⟨h01, h12, h23, h34, hp, ha, hl⟩ := seven_equations M x h
  exact Int.ofNat_dvd.mp (seven_equations_modulus_divides99 M
    (x 0) (x 1) (x 2) (x 3) (x 4) (x 156) hx h01 h12 h23 h34 hp ha hl)

theorem feasible_iff_divisor (M : Nat) : Feasible M ↔ M ∣ 99 := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact actual_covariance_modulus M x hx h
  · exact feasible_of_divisor M

theorem finite_feasible_iff_divisor (M : Nat) : FiniteFeasible M ↔ M ∣ 99 :=
  (finite_feasibility_iff M).trans (feasible_iff_divisor M)

theorem time_feasible_iff_divisor (M : Nat) : TimeFeasible M ↔ M ∣ 99 := by
  constructor
  · intro h
    exact (feasible_iff_divisor M).mp (time_feasible_implies_phase M h)
  · exact time_feasible_of_divisor M

theorem vector_feasible_iff_divisor (M : Nat) : VectorFeasible M ↔ M ∣ 99 := by
  constructor
  · intro h
    exact (feasible_iff_divisor M).mp (vector_feasible_implies_phase M h)
  · exact vector_feasible_of_divisor M

theorem all_moduli (M : Nat) (_hM : 2 ≤ M) : FiniteFeasible M ↔ M ∣ 99 :=
  finite_feasible_iff_divisor M

theorem time_all_moduli (M : Nat) (_hM : 2 ≤ M) : TimeFeasible M ↔ M ∣ 99 :=
  time_feasible_iff_divisor M

theorem vector_all_moduli (M : Nat) (_hM : 2 ≤ M) : VectorFeasible M ↔ M ∣ 99 :=
  vector_feasible_iff_divisor M

end PaperPhaseCarryCovariance

#print axioms PaperPhaseCarryCovariance.base_single_test
#print axioms PaperPhaseCarryCovariance.single_test_shape
#print axioms PaperPhaseCarryCovariance.single_test_iff
#print axioms PaperPhaseCarryCovariance.phase_charge
#print axioms PaperPhaseCarryCovariance.actual_single_signature
#print axioms PaperPhaseCarryCovariance.actual_single_equation
#print axioms PaperPhaseCarryCovariance.phaseEquation_evaluate
#print axioms PaperPhaseCarryCovariance.actual_phase_equation
#print axioms PaperPhaseCarryCovariance.seven_witness_tests
#print axioms PaperPhaseCarryCovariance.single_defect_eq
#print axioms PaperPhaseCarryCovariance.stable_site_witnesses
#print axioms PaperPhaseCarryCovariance.wrap_witness
#print axioms PaperPhaseCarryCovariance.carry_witness_two
#print axioms PaperPhaseCarryCovariance.carry_witness_three
#print axioms PaperPhaseCarryCovariance.seven_equations
#print axioms PaperPhaseCarryCovariance.seven_equations_modulus_divides99
#print axioms PaperPhaseCarryCovariance.standard_phase_weights
#print axioms PaperPhaseCarryCovariance.standard_parameters_covariance
#print axioms PaperPhaseCarryCovariance.feasible_of_divisor
#print axioms PaperPhaseCarryCovariance.charge_agreement_392
#print axioms PaperPhaseCarryCovariance.covariance_agreement_392
#print axioms PaperPhaseCarryCovariance.finite_feasibility_iff
#print axioms PaperPhaseCarryCovariance.time_charge
#print axioms PaperPhaseCarryCovariance.vector_charge
#print axioms PaperPhaseCarryCovariance.time_witnesses
#print axioms PaperPhaseCarryCovariance.vector_witness_tests
#print axioms PaperPhaseCarryCovariance.vector_witnesses
#print axioms PaperPhaseCarryCovariance.vector_witness_gcd
#print axioms PaperPhaseCarryCovariance.time_witness_gcd
#print axioms PaperPhaseCarryCovariance.actual_covariance_modulus
#print axioms PaperPhaseCarryCovariance.feasible_iff_divisor
#print axioms PaperPhaseCarryCovariance.finite_feasible_iff_divisor
#print axioms PaperPhaseCarryCovariance.time_feasible_iff_divisor
#print axioms PaperPhaseCarryCovariance.vector_feasible_iff_divisor
#print axioms PaperPhaseCarryCovariance.all_moduli
#print axioms PaperPhaseCarryCovariance.time_all_moduli
#print axioms PaperPhaseCarryCovariance.vector_all_moduli

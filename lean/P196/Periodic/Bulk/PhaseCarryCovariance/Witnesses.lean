import P196.Periodic.Bulk.PhaseCarryCovariance.Model

/-! The seven published perturbation identities are exact integer
equalities in all392 parameters. Their finite reduction uses the already
verified actual rec2 carries, rather than independent carry symbols. -/

namespace PaperPhaseCarryCovariance

open PaperSpatialWeightsMod198 PaperBulkLinearCharges

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem row0 : phaseEquation (singleTag 0 0 false) = [(1, -11), (0, 11)] := by
  decide +kernel
private theorem row1 : phaseEquation (singleTag 1 0 false) = [(1, 2), (2, -2)] := by
  decide +kernel
private theorem row2 : phaseEquation (singleTag 2 0 false) = [(3, -11), (2, 11)] := by
  decide +kernel
private theorem row3 : phaseEquation (singleTag 3 0 false) = [(3, 2), (4, -2)] := by
  decide +kernel
private theorem row4 : phaseEquation (singleTag 0 47 true) =
    [(0, -11 * (10 : Int) ^ 47), (1, (10 : Int) ^ 47 + 1)] := by
  decide +kernel
private theorem row5 : phaseEquation (singleTag 2 5 true) =
    [(3, 1100000), (2, -1100000), (156, 10000)] := by
  decide +kernel
private theorem row6 : phaseEquation (singleTag 3 5 true) =
    [(3, -200000), (4, -790000), (156, -20000)] := by
  decide +kernel

theorem seven_witness_tests :
    SingleTest (singleTag 0 0 false) ∧ SingleTest (singleTag 1 0 false) ∧
    SingleTest (singleTag 2 0 false) ∧ SingleTest (singleTag 3 0 false) ∧
    SingleTest (singleTag 0 47 true) ∧ SingleTest (singleTag 2 5 true) ∧
    SingleTest (singleTag 3 5 true) := by
  unfold SingleTest
  decide +kernel

def defect (x : Nat → Int) (t j : Nat) (positive : Bool) : Int :=
  signature (phaseWeights x) (singleTag t j positive) -
    signature (phaseWeights x) (baseTag t)

theorem single_defect_eq (x : Nat → Int) (t j : Nat) (positive : Bool) (hj : j < 48) :
    defect x t j positive = evaluate (phaseEquation (singleTag t j positive)) x := by
  rw [phaseEquation_evaluate, equationTerms_evaluate, equationValue_signature]
  have hp := (singleTag_data t j positive hj).1
  have he : singleTag t j positive =
      289 * t + (1 + 2 * j + if positive then 1 else 0) := by
    unfold singleTag
    omega
  have hs : slot (singleTag t j positive) ≠ 0 := by
    rw [he, slot_code t _ (by cases positive <;> simp <;> omega)]
    cases positive <;> simp <;> omega
  simp only [hs, if_false, hp, defect]

theorem stable_site_witnesses (x : Nat → Int) :
    defect x 0 0 false = -11 * (x 1 - x 0) ∧
    defect x 1 0 false = -2 * (x 2 - x 1) ∧
    defect x 2 0 false = -11 * (x 3 - x 2) ∧
    defect x 3 0 false = -2 * (x 4 - x 3) := by
  simp only [single_defect_eq x _ 0 _ (by decide), row0, row1, row2, row3,
    evaluate, Int.add_zero, Int.mul_sub]
  omega

theorem wrap_witness (x : Nat → Int) : defect x 0 47 true =
    ((10 : Int) ^ 47 + 1) * x 1 - 11 * (10 : Int) ^ 47 * x 0 := by
  rw [single_defect_eq x 0 47 true (by decide), row4]
  simp only [evaluate, Int.add_zero, Int.neg_mul]
  omega

theorem carry_witness_two (x : Nat → Int) : defect x 2 5 true =
    11 * (10 : Int) ^ 5 * (x 3 - x 2) + (10 : Int) ^ 4 * x 156 := by
  rw [single_defect_eq x 2 5 true (by decide), row5]
  simp only [evaluate, Int.add_zero]
  omega

theorem carry_witness_three (x : Nat → Int) : defect x 3 5 true =
    -79 * (10 : Int) ^ 4 * x 4 - 2 * (10 : Int) ^ 5 * x 3 -
      2 * (10 : Int) ^ 4 * x 156 := by
  rw [single_defect_eq x 3 5 true (by decide), row6]
  simp only [evaluate, Int.add_zero]
  omega

theorem actual_defect_zero (M : Int) (x : Nat → Int)
    (h : SingleCovariance M (phaseWeights x)) (t j : Nat) (positive : Bool)
    (hj : j < 48) (ht : SingleTest (singleTag t j positive)) :
    Cong M (defect x t j positive) 0 := by
  rw [single_defect_eq x t j positive hj]
  exact actual_phase_equation M x h _ ht

theorem seven_equations (M : Int) (x : Nat → Int)
    (h : SingleCovariance M (phaseWeights x)) :
    Cong M (11 * (x 1 - x 0)) 0 ∧ Cong M (2 * (x 2 - x 1)) 0 ∧
    Cong M (11 * (x 3 - x 2)) 0 ∧ Cong M (2 * (x 4 - x 3)) 0 ∧
    Cong M (((10 : Int) ^ 47 + 1) * x 1 - 11 * (10 : Int) ^ 47 * x 0) 0 ∧
    Cong M (11 * (10 : Int) ^ 5 * (x 3 - x 2) + (10 : Int) ^ 4 * x 156) 0 ∧
    Cong M (-79 * (10 : Int) ^ 4 * x 4 - 2 * (10 : Int) ^ 5 * x 3 -
      2 * (10 : Int) ^ 4 * x 156) 0 := by
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6⟩ := seven_witness_tests
  obtain ⟨he0, he1, he2, he3⟩ := stable_site_witnesses x
  have h0 := (actual_defect_zero M x h 0 0 false (by decide) hv0).mul_left (-1)
  have h1 := (actual_defect_zero M x h 1 0 false (by decide) hv1).mul_left (-1)
  have h2 := (actual_defect_zero M x h 2 0 false (by decide) hv2).mul_left (-1)
  have h3 := (actual_defect_zero M x h 3 0 false (by decide) hv3).mul_left (-1)
  have h4 := actual_defect_zero M x h 0 47 true (by decide) hv4
  have h5 := actual_defect_zero M x h 2 5 true (by decide) hv5
  have h6 := actual_defect_zero M x h 3 5 true (by decide) hv6
  rw [he0] at h0
  rw [he1] at h1
  rw [he2] at h2
  rw [he3] at h3
  rw [wrap_witness] at h4
  rw [carry_witness_two] at h5
  rw [carry_witness_three] at h6
  refine ⟨?_, ?_, ?_, ?_, h4, h5, h6⟩
  · simpa only [Int.neg_mul, Int.neg_neg, Int.one_mul, Int.mul_zero] using h0
  · simpa only [Int.neg_mul, Int.neg_neg, Int.one_mul, Int.mul_zero] using h1
  · simpa only [Int.neg_mul, Int.neg_neg, Int.one_mul, Int.mul_zero] using h2
  · simpa only [Int.neg_mul, Int.neg_neg, Int.one_mul, Int.mul_zero] using h3

end PaperPhaseCarryCovariance

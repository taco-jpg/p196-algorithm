import P196.Periodic.Bulk.PhaseCarryCovariance.Witnesses
import P196.Periodic.Bulk.PhaseCarryCovariance.Sufficiency

/-! The earlier time-varying384-carry and constant48-carry ansatzes are
literal special cases of the phase-multiplier family. Their original
three exact witness identities are retained as well as their full
actual-carry feasibility predicates. -/

namespace PaperPhaseCarryCovariance

open PaperSpatialWeightsMod198 PaperBulkLinearCharges MovingCorridorFlux PaperAffineRuns

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def timeParameters (alpha : Nat → Int) (i : Nat) : Int :=
  if i < 8 then 1 else alpha (i - 8)

def vectorParameters (alpha : Nat → Int) (i : Nat) : Int :=
  if i < 8 then 1 else alpha ((i - 8) % 48)

theorem time_charge (alpha : Nat → Int) (t : Nat) (ht : t < 8) (P d : Nat → Int) :
    charge (phaseWeights (timeParameters alpha)) t P d =
      prefixSum (fun j => (10 : Int) ^ j * (P j + alpha (48 * t + j) * d j)) 48 := by
  rw [phase_charge _ t ht]
  apply sum_congr
  intro j hj
  have hn : ¬8 + 48 * t + j < 8 := by omega
  have he : 8 + 48 * t + j - 8 = 48 * t + j := by omega
  simp only [timeParameters, ht, hn, if_true, if_false, he, Int.one_mul]

theorem vector_charge (alpha : Nat → Int) (t : Nat) (ht : t < 8) (P d : Nat → Int) :
    charge (phaseWeights (vectorParameters alpha)) t P d =
      prefixSum (fun j => (10 : Int) ^ j * (P j + alpha j * d j)) 48 := by
  rw [phase_charge _ t ht]
  apply sum_congr
  intro j hj
  have hn : ¬8 + 48 * t + j < 8 := by omega
  have he : (8 + 48 * t + j - 8) % 48 = j := by omega
  simp only [vectorParameters, ht, hn, if_true, if_false, he, Int.one_mul]

theorem time_witnesses (alpha : Nat → Int) :
    defect (timeParameters alpha) 0 47 true = 1 - (10 : Int) ^ 48 ∧
    defect (timeParameters alpha) 2 5 true = (10 : Int) ^ 4 * alpha 148 ∧
    defect (timeParameters alpha) 3 5 true =
      -99 * (10 : Int) ^ 4 - 2 * (10 : Int) ^ 4 * alpha 148 := by
  rw [wrap_witness, carry_witness_two, carry_witness_three]
  simp [timeParameters]

private theorem vector_row_one : phaseEquation (singleTag 0 2 true) =
    [(1, 1100), (0, -1100), (57, 10)] := by
  decide +kernel

private theorem vector_row_two : phaseEquation (singleTag 1 2 true) =
    [(2, -790), (1, -200), (57, -20), (105, -10)] := by
  decide +kernel

theorem vector_witness_tests : SingleTest (singleTag 0 2 true) ∧
    SingleTest (singleTag 1 2 true) := by
  unfold SingleTest
  decide +kernel

theorem vector_witnesses (alpha : Nat → Int) :
    defect (vectorParameters alpha) 0 47 true = 1 - (10 : Int) ^ 48 ∧
    defect (vectorParameters alpha) 0 2 true = 10 * alpha 1 ∧
    defect (vectorParameters alpha) 1 2 true = -990 - 30 * alpha 1 := by
  rw [wrap_witness, single_defect_eq _ 0 2 true (by decide),
    single_defect_eq _ 1 2 true (by decide), vector_row_one, vector_row_two]
  simp [evaluate, vectorParameters]
  omega

theorem vector_witness_gcd : Nat.gcd (10 ^ 48 - 1) 990 = 99 := by
  decide +kernel

theorem time_witness_gcd : Nat.gcd (10 ^ 48 - 1) (99 * 10 ^ 4) = 99 := by
  decide +kernel

def extendCoefficients {n : Nat} (x : Fin n → Int) (i : Nat) : Int :=
  if h : i < n then x ⟨i, h⟩ else 0

def TimeFeasible (M : Nat) : Prop :=
  ∃ alpha : Fin 384 → Int,
    SingleCovariance M (phaseWeights (timeParameters (extendCoefficients alpha)))

def VectorFeasible (M : Nat) : Prop :=
  ∃ alpha : Fin 48 → Int,
    SingleCovariance M (phaseWeights (vectorParameters (extendCoefficients alpha)))

theorem time_feasible_implies_phase (M : Nat) (h : TimeFeasible M) : Feasible M := by
  obtain ⟨alpha, h⟩ := h
  exact ⟨timeParameters (extendCoefficients alpha), Cong.refl M 1, h⟩

theorem vector_feasible_implies_phase (M : Nat) (h : VectorFeasible M) : Feasible M := by
  obtain ⟨alpha, h⟩ := h
  exact ⟨vectorParameters (extendCoefficients alpha), Cong.refl M 1, h⟩

theorem time_feasible_of_divisor (M : Nat) (hM : M ∣ 99) : TimeFeasible M := by
  refine ⟨fun _ => 0, ?_⟩
  have he : timeParameters (extendCoefficients (fun _ : Fin 384 => (0 : Int))) =
      standardParameters := by
    funext i
    simp only [timeParameters, standardParameters, extendCoefficients]
    split <;> simp
  rw [he]
  exact standard_parameters_covariance M hM

theorem vector_feasible_of_divisor (M : Nat) (hM : M ∣ 99) : VectorFeasible M := by
  refine ⟨fun _ => 0, ?_⟩
  have he : vectorParameters (extendCoefficients (fun _ : Fin 48 => (0 : Int))) =
      standardParameters := by
    funext i
    simp only [vectorParameters, standardParameters, extendCoefficients]
    split <;> simp
  rw [he]
  exact standard_parameters_covariance M hM

end PaperPhaseCarryCovariance

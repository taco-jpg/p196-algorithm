import P196.CarryArithmetic.SpatialWeightsMod198.Verified
import P196.CarryArithmetic.SpatialWeightsMod198.Standard

/-! The original base and signed single-site test family, with eight
phase multipliers and 384 independent descending-carry coefficients.
The carry equations and decimal digit update are the actual ones already
verified for the imported rec2 data. No adjacent-pair test is assumed. -/

namespace PaperPhaseCarryCovariance

open PaperSpatialWeightsMod198 PaperBulkLinearCharges MovingCorridorFlux PaperAffineRuns

set_option maxRecDepth 10000

def SingleTest (tag : Nat) : Prop := validTag tag = true ∧ slot tag ≤ 96

theorem base_single_test (t : Nat) (ht : t < 8) : SingleTest (baseTag t) := by
  refine ⟨reference_tests_valid t ht, ?_⟩
  unfold slot baseTag
  omega

theorem single_test_shape (tag : Nat) (h : SingleTest tag) :
    ∃ t, t < 8 ∧ (tag = baseTag t ∨
      ∃ j, j < 48 ∧ ∃ positive, tag = singleTag t j positive) := by
  have hb := (validTag_bounds tag h.1).1
  have hs := h.2
  have hp : phase tag < 8 := by unfold phase; omega
  have he : tag = 289 * phase tag + slot tag := by unfold phase slot; omega
  refine ⟨phase tag, hp, ?_⟩
  by_cases hz : slot tag = 0
  · left
    unfold baseTag
    omega
  · right
    refine ⟨(slot tag - 1) / 2, by omega, ?_⟩
    by_cases hm : (slot tag - 1) % 2 = 0
    · refine ⟨false, ?_⟩
      simp only [singleTag, Bool.false_eq_true, if_false]
      omega
    · refine ⟨true, ?_⟩
      simp only [singleTag, if_true]
      omega

theorem single_test_iff (t j : Nat) (positive : Bool)
    (ht : t < 8) (hj : j < 48) :
    SingleTest (singleTag t j positive) ↔
      ∀ i, i < 48 → 0 ≤ input (singleTag t j positive) i ∧
        input (singleTag t j positive) i ≤ 18 := by
  constructor
  · intro h
    exact (validTag_bounds _ h.1).2
  · intro h
    refine ⟨(validTag_iff _).mpr ⟨(source_codes_bounded t j ht hj positive false).2.1, h⟩, ?_⟩
    have he : singleTag t j positive =
        289 * t + (1 + 2 * j + if positive then 1 else 0) := by
      unfold singleTag
      omega
    rw [he, slot_code t _ (by cases positive <;> simp <;> omega)]
    cases positive <;> simp <;> omega

/-- Coordinates zero through seven are beta; coordinates eight through
391 are alpha in phase-major order. -/
def parameterIndex (i : Nat) : Nat := if i < 384 then i / 48 else 8 + i - 384
def weightFactor (i : Nat) : Int := (10 : Int) ^ (i % 48)
def phaseWeights (x : Nat → Int) (i : Nat) : Int := weightFactor i * x (parameterIndex i)

theorem phase_charge (x : Nat → Int) (t : Nat) (ht : t < 8) (P d : Nat → Int) :
    charge (phaseWeights x) t P d =
      prefixSum (fun j => (10 : Int) ^ j *
        (x t * P j + x (8 + 48 * t + j) * d j)) 48 := by
  apply sum_congr
  intro j hj
  have hl : 48 * t + j < 384 := by omega
  have hr : ¬384 + 48 * t + j < 384 := by omega
  have hli : (48 * t + j) / 48 = t := by omega
  have hri : 8 + (384 + 48 * t + j) - 384 = 8 + 48 * t + j := by omega
  have hlm : (48 * t + j) % 48 = j := by omega
  have hrm : (384 + 48 * t + j) % 48 = j := by omega
  simp only [phaseWeights, parameterIndex, weightFactor, hl, hr, if_true, if_false,
    hli, hri, hlm, hrm, Int.mul_add]
  congr 1 <;> ac_rfl

def SingleCovariance (M : Int) (w : Nat → Int) : Prop :=
  ∀ tag, SingleTest tag → ∀ a d : Nat → Int,
    CyclicCarry true (input tag) a → CyclicCarry false (input tag) d →
      ∀ e : Nat → Int, CyclicCarry false (actualStep (clock tag) (input tag) a d) e →
        Cong M (charge w (nextPhase tag) (actualStep (clock tag) (input tag) a d) e)
          (multiplier tag * charge w (phase tag) (input tag) d)

def Feasible (M : Nat) : Prop :=
  ∃ x : Nat → Int, Cong M (x 0) 1 ∧ SingleCovariance M (phaseWeights x)

theorem full_covariance_restrict (M : Int) (w : Nat → Int)
    (h : ActualCovariance M w) : SingleCovariance M w := by
  intro tag ht
  exact h tag ht.1

theorem actual_single_signature (M : Int) (w : Nat → Int)
    (h : SingleCovariance M w) (tag : Nat) (ht : SingleTest tag) :
    Cong M (signature w tag) 0 := by
  have hd := actual_carry_semantics tag ht.1
  have hh := h tag ht (bit (witness tag).ascending) (oldD tag) hd.1 hd.2.1
    (newD tag) hd.2.2.2
  simpa only [signature, newRow, output, Cong, Int.sub_zero] using hh

theorem actual_single_equation (M : Int) (w : Nat → Int)
    (h : SingleCovariance M w) (tag : Nat) (ht : SingleTest tag) :
    Cong M (evaluate (equationTerms tag) w) 0 := by
  have hb := (validTag_bounds tag ht.1).1
  have hp : phase tag < 8 := by unfold phase; omega
  exact source_equation_cong M w tag
    (actual_single_signature M w h tag ht)
    (actual_single_signature M w h (baseTag (phase tag)) (base_single_test _ hp))

/-- Substitute the specified geometric pair and carry weights into the
literal integer perturbation equation. -/
def phaseTerms (ts : Terms) : Terms :=
  ts.map (fun term => (parameterIndex term.1, term.2 * weightFactor term.1))

theorem phaseTerms_evaluate (ts : Terms) (x : Nat → Int) :
    evaluate (phaseTerms ts) x = evaluate ts (phaseWeights x) := by
  induction ts with
  | nil => rfl
  | cons term ts ih =>
    rcases term with ⟨i, c⟩
    simp only [phaseTerms, List.map_cons, evaluate, phaseWeights] at *
    rw [ih, Int.mul_assoc]

def phaseEquation (tag : Nat) : Terms := normalize (phaseTerms (equationTerms tag))

theorem phaseEquation_evaluate (tag : Nat) (x : Nat → Int) :
    evaluate (phaseEquation tag) x = evaluate (equationTerms tag) (phaseWeights x) := by
  rw [phaseEquation, evaluate_normalize, phaseTerms_evaluate]

theorem actual_phase_equation (M : Int) (x : Nat → Int)
    (h : SingleCovariance M (phaseWeights x)) (tag : Nat) (ht : SingleTest tag) :
    Cong M (evaluate (phaseEquation tag) x) 0 := by
  rw [phaseEquation_evaluate]
  exact actual_single_equation M (phaseWeights x) h tag ht

end PaperPhaseCarryCovariance

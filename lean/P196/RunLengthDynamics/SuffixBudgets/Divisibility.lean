import P196.RunLengthDynamics.SuffixBudgets.Optimization
import P196.BulkCarryArithmetic.Arithmetic.Modular

/-! The exact mod-9 charge constraints of REPORT_215 equation (24), including
signed adjacent-label differences, are equivalent to the suffix divisibilities
used by the optimization theorem. -/

namespace PaperSuffixBudgets

def chargeModulus (a : Int) : Nat := 9 / Nat.gcd a.natAbs 9

theorem chargeModulus_positive (a : Int) : 0 < chargeModulus a := by
  simpa only [chargeModulus, Nat.gcd_comm] using
    Nat.div_gcd_pos_of_pos_left a.natAbs (show 0 < 9 by omega)

theorem congruence_iff_dvd (a : Int) (R : Nat) :
    (a * (R : Int)) % 9 = 0 ↔ chargeModulus a ∣ R := by
  rw [← Int.dvd_iff_emod_eq_zero]
  change ((9 : Nat) : Int) ∣ a * (R : Int) ↔ _
  rw [Int.ofNat_dvd_left, Int.natAbs_mul]
  change 9 ∣ a.natAbs * R ↔ _
  rw [Nat.mul_comm a.natAbs R,
    PaperBulkArithmetic.gcd_reduction 9 a.natAbs R (by omega)]
  simp only [PaperBulkArithmetic.denominator, chargeModulus, Nat.gcd_comm]

def differences (a : Int) : List Int → List Int
  | [] => []
  | b :: bs => (a - b) :: differences b bs

def bandCharges : List Int → List Int
  | [] => []
  | a :: as => a :: differences a as

def bandModuli (labels : List Int) : List Nat :=
  (bandCharges labels).map chargeModulus

def ChargeFeasible : List Int → List Nat → Prop
  | [], [] => True
  | a :: as, g :: gs => 0 < g ∧ (a * ((g + gs.sum : Nat) : Int)) % 9 = 0 ∧ ChargeFeasible as gs
  | _, _ => False

theorem charges_iff_divisibilities (cs : List Int) (gs : List Nat) :
    ChargeFeasible cs gs ↔ Feasible (cs.map chargeModulus) gs := by
  induction cs generalizing gs with
  | nil => cases gs <;> rfl
  | cons a as ih =>
      cases gs with
      | nil => rfl
      | cons g gs =>
          simp only [ChargeFeasible, List.map_cons, Feasible,
            congruence_iff_dvd, ih]

theorem charge_moduli_positive (cs : List Int) : PositiveModuli (cs.map chargeModulus) := by
  intro d hd
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
  exact chargeModulus_positive a

theorem band_moduli_positive (labels : List Int) : PositiveModuli (bandModuli labels) :=
  charge_moduli_positive (bandCharges labels)

theorem band_exact_minimum (labels : List Int) :
    ChargeFeasible (bandCharges labels) (optimalGains (bandModuli labels)) ∧
      (optimalGains (bandModuli labels)).sum = optimalTotal (bandModuli labels) ∧
      ∀ gs, ChargeFeasible (bandCharges labels) gs →
        optimalTotal (bandModuli labels) ≤ gs.sum := by
  have hd := band_moduli_positive labels
  have h := exact_minimum (bandModuli labels) hd
  exact ⟨(charges_iff_divisibilities _ _).mpr h.1, h.2.1,
    fun gs hg => h.2.2 gs ((charges_iff_divisibilities _ _).mp hg)⟩

theorem band_suffix_minima (labels : List Int) (gs : List Nat)
    (h : ChargeFeasible (bandCharges labels) gs) (j : Nat) :
    ((optimalGains (bandModuli labels)).drop j).sum = optimalTotal ((bandModuli labels).drop j) ∧
      optimalTotal ((bandModuli labels).drop j) ≤ (gs.drop j).sum :=
  every_suffix_minimum _ _ (band_moduli_positive labels)
    ((charges_iff_divisibilities _ _).mp h) j

end PaperSuffixBudgets

#print axioms PaperSuffixBudgets.congruence_iff_dvd
#print axioms PaperSuffixBudgets.charges_iff_divisibilities
#print axioms PaperSuffixBudgets.band_exact_minimum
#print axioms PaperSuffixBudgets.band_suffix_minima

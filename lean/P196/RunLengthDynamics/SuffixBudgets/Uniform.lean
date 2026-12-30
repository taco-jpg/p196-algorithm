import P196.RunLengthDynamics.SuffixBudgets.OrdinaryBudget

/-! The all-unit specialization and the parity-dependent saturation
correction in REPORT_215 equations (23) and (27). -/

namespace PaperSuffixBudgets

theorem uniform_optimal_total (r d : Nat) (hd : 0 < d) :
    optimalTotal (List.replicate r d) = r * d := by
  induction r with
  | zero => simp [optimalTotal]
  | succ r ih =>
      simp only [List.replicate_succ, optimalTotal, ih, leastAbove,
        Nat.mul_div_left _ hd, Nat.succ_mul]
      simp [Nat.mul_add, Nat.mul_comm]

theorem uniform_optimal_gains (r d : Nat) (hd : 0 < d) :
    optimalGains (List.replicate r d) = List.replicate r d := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [List.replicate_succ, optimalGains, ih]
      have h1 := uniform_optimal_total (r+1) d hd
      rw [List.replicate_succ] at h1
      rw [h1, uniform_optimal_total r d hd, Nat.succ_mul]
      simp
      omega

theorem differences_length (a : Int) (as : List Int) : (differences a as).length = as.length := by
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih => simpa [differences] using congrArg Nat.succ (ih b)

theorem bandCharges_length (labels : List Int) : (bandCharges labels).length = labels.length := by
  cases labels with
  | nil => rfl
  | cons a as => simp [bandCharges, differences_length]

def UnitCharges (labels : List Int) : Prop :=
  ∀ a ∈ bandCharges labels, Nat.gcd a.natAbs 9 = 1

theorem unit_charge_moduli (cs : List Int) (h : ∀ a ∈ cs, Nat.gcd a.natAbs 9 = 1) :
    cs.map chargeModulus = List.replicate cs.length 9 := by
  induction cs with
  | nil => rfl
  | cons a as ih =>
      have ha : chargeModulus a = 9 := by simp [chargeModulus, h a (by simp)]
      simp only [List.map_cons, List.length_cons, List.replicate_succ, ha]
      rw [ih (fun b hb => h b (by simp [hb]))]

theorem unit_band_moduli (labels : List Int) (h : UnitCharges labels) :
    bandModuli labels = List.replicate labels.length 9 := by
  rw [bandModuli, unit_charge_moduli _ h, bandCharges_length]

theorem unit_exact_optimum (labels : List Int) (h : UnitCharges labels) :
    optimalTotal (bandModuli labels) = 9 * labels.length ∧
      optimalGains (bandModuli labels) = List.replicate labels.length 9 := by
  rw [unit_band_moduli labels h]
  exact ⟨by simpa [Nat.mul_comm] using uniform_optimal_total labels.length 9 (by omega),
    uniform_optimal_gains labels.length 9 (by omega)⟩

theorem uniform_divisibilities (r d : Nat) (gs : List Nat)
    (h : Feasible (List.replicate r d) gs) :
    d ∣ gs.sum ∧ ∀ g ∈ gs, d ∣ g ∧ 0 < g := by
  induction r generalizing gs with
  | zero =>
      cases gs with
      | nil => exact ⟨Nat.dvd_zero d, by simp⟩
      | cons g gs => exact False.elim h
  | succ r ih =>
      cases gs with
      | nil => exact False.elim h
      | cons g gs =>
          have ht := ih gs h.2.2
          have hg : d ∣ g := (Nat.dvd_add_iff_left ht.1).mpr h.2.1
          refine ⟨h.2.1, ?_⟩
          intro t hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨hg, h.1⟩
          · exact ht.2 t hm

theorem unit_each_gain (labels : List Int) (gs : List Nat)
    (hu : UnitCharges labels) (h : ChargeFeasible (bandCharges labels) gs) :
    ∀ g ∈ gs, 9 ∣ g ∧ 9 ≤ g := by
  have hf := (charges_iff_divisibilities _ _).mp h
  change Feasible (bandModuli labels) gs at hf
  rw [unit_band_moduli labels hu] at hf
  have hd := (uniform_divisibilities labels.length 9 gs hf).2
  intro g hg
  exact ⟨(hd g hg).1, Nat.le_of_dvd (hd g hg).2 (hd g hg).1⟩

open DecimalDigits FoldedDecimal OverflowCarryNormalization

/-- A supplied actual unit-charge band return grows every paired band by at
least nine and therefore takes at least 36 times the number of bands. -/
theorem actual_unit_period_bound (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hreturn : (iterPairs q L m).2 0 = q 0)
    (labels : List Int) (gs : List Nat)
    (hwidth : (iterPairs q L m).1 = L + 2 * gs.sum)
    (hcharges : ChargeFeasible (bandCharges labels) gs) (hu : UnitCharges labels) :
    36 * labels.length ≤ m := by
  have hb := actual_band_period_bound q L m ha hreturn labels gs hwidth hcharges
  rw [(unit_exact_optimum labels hu).1] at hb
  omega

theorem actual_unit_odd_period_bound (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hreturn : P196.Agent4.WholeWord.prefix3 (iterPairs q L m).2 =
      P196.Agent4.WholeWord.prefix3 q)
    (labels : List Int) (gs : List Nat)
    (hwidth : (iterPairs q L m).1 = L + 2 * gs.sum)
    (hcharges : ChargeFeasible (bandCharges labels) gs) (hu : UnitCharges labels)
    (hodd : labels.length % 2 = 1) (hsix : m % 6 = 0) :
    36 * labels.length + 6 ≤ m := by
  have he := (unit_exact_optimum labels hu).1
  have hb := actual_prefix_period_bound q L m ha hL hreturn labels gs hwidth hcharges
    (by rw [he]; omega) (by rw [he]; omega) hsix
  rw [he] at hb
  omega

end PaperSuffixBudgets

#print axioms PaperSuffixBudgets.uniform_optimal_total
#print axioms PaperSuffixBudgets.uniform_optimal_gains
#print axioms PaperSuffixBudgets.unit_exact_optimum
#print axioms PaperSuffixBudgets.unit_each_gain
#print axioms PaperSuffixBudgets.actual_unit_period_bound
#print axioms PaperSuffixBudgets.actual_unit_odd_period_bound

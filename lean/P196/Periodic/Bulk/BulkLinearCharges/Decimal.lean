import P196.Periodic.Bulk.BulkLinearCharges.Counting
import P196.Periodic.Bulk.FiniteControls.K1Charges

/-! The source's rec2 specialization: exactly 99 weight classes, precisely
ordinary mod-nine and alternating mod-eleven information, and zero charge
on every stored row for every classified carry-free weight. -/

namespace PaperBulkLinearCharges

open MovingCorridorFlux PaperAffineRuns

theorem divisor99_iff (x : Int) : (99 : Int) ∣ x ↔ (9 : Int) ∣ x ∧ (11 : Int) ∣ x := by
  constructor
  · intro h
    exact ⟨Int.dvd_trans (by decide : (9 : Int) ∣ 99) h,
      Int.dvd_trans (by decide : (11 : Int) ∣ 99) h⟩
  · rintro ⟨h9, h11⟩
    have ha : (99 : Int) ∣ 9 * x :=
      (Int.mul_dvd_mul_iff_left (a := 9) (b := 11) (c := x) (by decide)).mpr h11
    have hb : (99 : Int) ∣ 11 * x :=
      (Int.mul_dvd_mul_iff_left (a := 11) (b := 9) (c := x) (by decide)).mpr h9
    have hh := Int.dvd_sub (Int.dvd_trans ha (Int.dvd_mul_left 5 (9 * x)))
      (Int.dvd_trans hb (Int.dvd_mul_left 4 (11 * x)))
    have he : 5 * (9 * x) - 4 * (11 * x) = x := by omega
    rwa [he] at hh

theorem congruence99_iff (x y : Int) : Cong 99 x y ↔ Cong 9 x y ∧ Cong 11 x y :=
  divisor99_iff (x - y)

theorem decimal48_seed (z : Int) : Seed 10 99 48 z := by
  rw [seed_parity_iff]
  change (99 : Int) ∣ 100 * z - z
  have he : 100 * z - z = 99 * z := by omega
  rw [he]
  exact Int.dvd_mul_right 99 z

theorem decimal48_classification (q : Nat → Int) :
    FormallyCarryFree 10 99 48 q ↔ ∃ z, ∀ i, i < 48 → Cong 99 (q i) (10 ^ i * z) := by
  rw [formal_classification 10 99 48 q (by decide)]
  constructor
  · rintro ⟨z, h⟩
    exact ⟨z, h.1⟩
  · rintro ⟨z, h⟩
    exact ⟨z, h, decimal48_seed z⟩

theorem decimal48_count : (chargeWeights 10 99 48).length = 99 := by
  rw [chargeWeights_length]
  decide +kernel

theorem geometric_charge (b M z : Int) (m : Nat) (q P : Nat → Int)
    (hq : ∀ i, i < m → Cong M (q i) (b ^ i * z)) :
    Cong M (dot m q P) (z * dot m (fun i => b ^ i) P) := by
  have hh := dot_congr_left M m q (fun i => b ^ i * z) P hq
  have he : (fun i => b ^ i * z) = (fun i => z * b ^ i) := by
    funext i
    exact Int.mul_comm _ _
  rwa [he, dot_smul_left] at hh

def alternatingCharge (m : Nat) (P : Nat → Int) : Int :=
  dot m (fun i => (-1 : Int) ^ i) P

private theorem one_power (n : Nat) : (1 : Int) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Int.pow_succ, ih, Int.mul_one]

theorem decimal_mod9 (m : Nat) (P : Nat → Int) :
    Cong 9 (dot m (fun i => (10 : Int) ^ i) P) (prefixSum P m) := by
  have h0 : Cong 9 (10 : Int) 1 := by unfold Cong; decide
  have hh := dot_congr_left 9 m (fun i => (10 : Int) ^ i) (fun _ => 1) P
    (fun i _ => by simpa only [one_power] using h0.pow i)
  simpa only [dot, Int.one_mul] using hh

theorem decimal_mod11 (m : Nat) (P : Nat → Int) :
    Cong 11 (dot m (fun i => (10 : Int) ^ i) P) (alternatingCharge m P) := by
  have h0 : Cong 11 (10 : Int) (-1) := by unfold Cong; decide
  exact dot_congr_left 11 m _ _ P (fun i _ => h0.pow i)

theorem decimal_charge_zero_iff (m : Nat) (P : Nat → Int) :
    Cong 99 (dot m (fun i => (10 : Int) ^ i) P) 0 ↔
      Cong 9 (prefixSum P m) 0 ∧ Cong 11 (alternatingCharge m P) 0 := by
  rw [congruence99_iff, (decimal_mod9 m P).zero_iff, (decimal_mod11 m P).zero_iff]

theorem decimal_weighted_zero_iff (m : Nat) (q P : Nat → Int) (z : Int)
    (hq : ∀ i, i < m → Cong 99 (q i) (10 ^ i * z)) :
    Cong 99 (dot m q P) 0 ↔
      Cong 9 (z * prefixSum P m) 0 ∧ Cong 11 (z * alternatingCharge m P) 0 := by
  rw [(geometric_charge 10 99 z m q P hq).zero_iff, congruence99_iff,
    ((decimal_mod9 m P).mul_left z).zero_iff, ((decimal_mod11 m P).mul_left z).zero_iff]

private theorem sum_head (f : Nat → Int) (n : Nat) :
    prefixSum f (n + 1) = f 0 + prefixSum (fun i => f (i + 1)) n := by
  have hh := prefixSum_shift f 1 n
  simp only [window, prefixSum] at hh ⊢
  omega

theorem chargeAux_eq_dot (j : Nat) (w : List Int) :
    K1Charges.chargeAux j w = prefixSum (fun i => (10 : Int) ^ (j + i) * w.getD i 0) w.length := by
  induction w generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [K1Charges.chargeAux, List.length_cons, sum_head]
    simp only [List.getD_cons_zero, Nat.add_zero, List.getD_cons_succ]
    rw [ih]
    congr 1
    apply sum_congr
    intro i _
    rw [show j + 1 + i = j + (i + 1) by omega]

theorem charge_eq_dot (w : List Int) :
    K1Charges.charge w = dot w.length (fun i => (10 : Int) ^ i) (fun i => w.getD i 0) := by
  simpa only [K1Charges.charge, dot, Nat.zero_add] using chargeAux_eq_dot 0 w

theorem rec2_all_classified_charges_zero (q : Nat → Int)
    (hq : FormallyCarryFree 10 99 48 q) (w : List Int) (hw : w ∈ K1Charges.W2) :
    Cong 99 (dot 48 q (fun i => w.getD i 0)) 0 := by
  obtain ⟨z, hz⟩ := (decimal48_classification q).mp hq
  have hlen : w.length = 48 := K1Charges.rec2_row_charges_zero.2.1 w hw
  have hbase : Cong 99 (dot 48 (fun i => (10 : Int) ^ i) (fun i => w.getD i 0)) 0 := by
    rw [← hlen, ← charge_eq_dot, cong_zero_iff]
    exact Int.dvd_of_emod_eq_zero (K1Charges.rec2_row_charges_zero.2.2 w hw)
  have hh := (geometric_charge 10 99 z 48 q (fun i => w.getD i 0) hz).trans (hbase.mul_left z)
  simpa only [Int.mul_zero] using hh

#print axioms decimal48_classification
#print axioms decimal48_count
#print axioms decimal_charge_zero_iff
#print axioms decimal_weighted_zero_iff
#print axioms charge_eq_dot
#print axioms rec2_all_classified_charges_zero

end PaperBulkLinearCharges

import P196.Dynamics.RepunitQuotients.OrdinaryBridge.Digits
import P196.Dynamics.RepunitQuotients.OrdinaryBridge.Padding

/-! The exact ordinary-integer bridge for the X07 guarded quotient dynamics. -/
namespace X07GuardBridge
open DecimalDigits ExactLengthResidues Lychrel196 DecimalQuantitativeMass

theorem guardedDigits_source (d : Nat → Nat) (m k q : Nat)
    (hd : ∀ i, i < m → d i ≤ 9) (ha : value d m + q = 10 ^ m) :
    value (guardedDigits d m k) (m + k + m) = (10 ^ (m + k) - 1) * q := by
  have hc := value_nineComp_add d m hd
  have hq : value (nineComp d) m + 1 = q := by omega
  have h9 := value_nines_add_one k
  have hp : 0 < 10 ^ (m + k) := Nat.pow_pos (by decide)
  have he : value (guardedDigits d m k) (m + k + m) + q = 10 ^ (m + k) * q := by
    rw [guardedDigits_value]
    calc
      value d m + 10 ^ m * (value (fun _ => 9) k + 10 ^ k * value (nineComp d) m) + q
          = 10 ^ m * (value (fun _ => 9) k + 1) +
              10 ^ (m + k) * value (nineComp d) m := by
            simp only [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_assoc]
            omega
      _ = 10 ^ (m + k) * (value (nineComp d) m + 1) := by
        rw [h9, Nat.pow_add, Nat.mul_add, Nat.mul_one]
        omega
      _ = 10 ^ (m + k) * q := by rw [hq]
  have he' : (10 ^ (m + k) - 1) * q + q = 10 ^ (m + k) * q := by
    have hh := congrArg (fun x => x * q)
      (Nat.sub_add_cancel (by omega : 1 ≤ 10 ^ (m + k)))
    simpa only [Nat.add_mul, Nat.one_mul] using hh
  omega

theorem guardedDigits_reverse (d : Nat → Nat) (m k : Nat)
    (hd : ∀ i, i < m → d i ≤ 9) :
    value (reflected (guardedDigits d m k) (m + k + m)) (m + k + m) =
      (10 ^ (m + k) - 1) * (1 + value (reflected d m) m) := by
  have hc := reflected_nineComp_add d m hd
  have h9 := value_nines_add_one k
  have hp : 0 < 10 ^ (m + k) := Nat.pow_pos (by decide)
  have he : value (reflected (guardedDigits d m k) (m + k + m)) (m + k + m) +
      (1 + value (reflected d m) m) =
        10 ^ (m + k) * (1 + value (reflected d m) m) := by
    rw [guardedDigits_reverse_value]
    calc
      value (reflected (nineComp d) m) m +
          10 ^ m * (value (fun _ => 9) k + 10 ^ k * value (reflected d m) m) +
          (1 + value (reflected d m) m)
          = 10 ^ m * (value (fun _ => 9) k + 1) +
              10 ^ (m + k) * value (reflected d m) m := by
            simp only [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_assoc]
            omega
      _ = 10 ^ (m + k) * (1 + value (reflected d m) m) := by
        rw [h9, Nat.pow_add, Nat.mul_add, Nat.mul_one]
  have he' : (10 ^ (m + k) - 1) * (1 + value (reflected d m) m) +
      (1 + value (reflected d m) m) =
        10 ^ (m + k) * (1 + value (reflected d m) m) := by
    have hh := congrArg (fun x => x * (1 + value (reflected d m) m))
      (Nat.sub_add_cancel (by omega : 1 ≤ 10 ^ (m + k)))
    simpa only [Nat.add_mul, Nat.one_mul] using hh
  omega

theorem complement_leading_lt_nine (d : Nat → Nat) (m q : Nat) (hm : 0 < m)
    (hd : ∀ i, i < m → d i ≤ 9) (ha : value d m + q = 10 ^ m)
    (hlo : 10 ^ (m - 1) < q) : d (m - 1) ≤ 8 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  change 10 ^ j < q at hlo
  change d j ≤ 8
  have hb := hd j (by omega)
  by_cases hn : d j ≤ 8
  · exact hn
  · have he : d j = 9 := by omega
    simp only [value, Nat.pow_succ, he] at ha
    omega

theorem reverse_repunit_mul (h m q : Nat) (hm : 0 < m) (hmh : m ≤ h)
    (hlo : 10 ^ (m - 1) < q) (hhi : q < 10 ^ m) :
    reverse10 ((10 ^ h - 1) * q) =
      (10 ^ h - 1) * (1 + paddedReverse m (10 ^ m - q)) := by
  let d := paddedDigits (10 ^ m - q)
  let k := h - m
  have hp1 : 0 < 10 ^ (m - 1) := Nat.pow_pos (by decide)
  have hq : 0 < q := by omega
  have hmk : m + k = h := by dsimp [k]; omega
  have hd : ∀ i, i < m → d i ≤ 9 := fun i _ => paddedDigits_bound _ i
  have ha : value d m + q = 10 ^ m := by
    rw [paddedDigits_value _ _ (by omega : 10 ^ m - q < 10 ^ m)]
    omega
  have hval := guardedDigits_source d m k q hd ha
  have hl := complement_leading_lt_nine d m q hm hd ha hlo
  have hr := reverse10_value (guardedDigits d m k) (m + k + m)
    (guardedDigits_bounded d m k hd)
    (Or.inr (guardedDigits_leading d m k hm hl))
  rw [hval, guardedDigits_reverse d m k hd, hmk] at hr
  exact hr

theorem step_repunit_mul (h m q : Nat) (hm : 0 < m) (hmh : m ≤ h)
    (hlo : 10 ^ (m - 1) < q) (hhi : q < 10 ^ m) :
    step ((10 ^ h - 1) * q) =
      (10 ^ h - 1) * (q + 1 + paddedReverse m (10 ^ m - q)) := by
  rw [step, reverse_repunit_mul h m q hm hmh hlo hhi]
  simp [Nat.mul_add, Nat.add_assoc]

end X07GuardBridge

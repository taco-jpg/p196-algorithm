import P196.Obstructions.ResidueFilters.FixedModulusSaturation.PalindromeDigits

/-! Fixed-width decimal block arithmetic used by the exact X07 integer bridge. -/
namespace X07GuardBridge
open DecimalDigits ExactLengthResidues Lychrel196

def joinDigits (a : Nat → Nat) (m : Nat) (b : Nat → Nat) (i : Nat) : Nat :=
  if i < m then a i else b (i - m)

theorem value_joinDigits (a b : Nat → Nat) (m n : Nat) :
    value (joinDigits a m b) (m + n) = value a m + 10 ^ m * value b n := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, value, Nat.mul_zero, Nat.add_zero]
    apply value_congr
    intro i hi
    simp [joinDigits, hi]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega, value, ih, value]
    simp only [joinDigits, show ¬ m + n < m by omega, if_false,
      Nat.add_sub_cancel_left, Nat.pow_add, Nat.mul_add]
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]

theorem reflected_joinDigits (a b : Nat → Nat) (m n : Nat) :
    value (reflected (joinDigits a m b) (m + n)) (m + n) =
      value (reflected b n) n + 10 ^ n * value (reflected a m) m := by
  have he : value (reflected (joinDigits a m b) (m + n)) (m + n) =
      value (joinDigits (reflected b n) n (reflected a m)) (n + m) := by
    rw [Nat.add_comm n m]
    apply value_congr
    intro i hi
    by_cases hni : i < n
    · simp only [reflected, joinDigits, hni, if_true,
        show ¬ m + n - 1 - i < m by omega, if_false]
      congr 1
      omega
    · simp only [reflected, joinDigits, hni, if_false,
        show m + n - 1 - i < m by omega, if_true]
      congr 1
      omega
  rw [he, value_joinDigits]

theorem value_nines_add_one (n : Nat) :
    value (fun _ => 9) n + 1 = 10 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [value, Nat.pow_succ]
    omega

def nineComp (d : Nat → Nat) (i : Nat) : Nat := 9 - d i

theorem value_nineComp_add (d : Nat → Nat) (n : Nat)
    (hd : ∀ i, i < n → d i ≤ 9) :
    value (nineComp d) n + value d n + 1 = 10 ^ n := by
  have he : value (fun i => nineComp d i + d i) n = value (fun _ => 9) n := by
    apply value_congr
    intro i hi
    have := hd i hi
    simp only [nineComp]
    omega
  rw [value_add] at he
  rw [he, value_nines_add_one]

theorem reflected_nineComp_add (d : Nat → Nat) (n : Nat)
    (hd : ∀ i, i < n → d i ≤ 9) :
    value (reflected (nineComp d) n) n + value (reflected d n) n + 1 = 10 ^ n := by
  apply value_nineComp_add (reflected d n) n
  intro i hi
  exact hd (n - 1 - i) (by omega)

def guardedDigits (d : Nat → Nat) (m k : Nat) : Nat → Nat :=
  joinDigits d m (joinDigits (fun _ => 9) k (nineComp d))

theorem guardedDigits_value (d : Nat → Nat) (m k : Nat) :
    value (guardedDigits d m k) (m + k + m) =
      value d m + 10 ^ m * (value (fun _ => 9) k + 10 ^ k * value (nineComp d) m) := by
  rw [show m + k + m = m + (k + m) by omega]
  unfold guardedDigits
  rw [value_joinDigits, value_joinDigits]

theorem guardedDigits_reverse_value (d : Nat → Nat) (m k : Nat) :
    value (reflected (guardedDigits d m k) (m + k + m)) (m + k + m) =
      value (reflected (nineComp d) m) m +
        10 ^ m * (value (fun _ => 9) k + 10 ^ k * value (reflected d m) m) := by
  have he : value (reflected (fun _ => 9) k) k = value (fun _ => 9) k := rfl
  rw [show m + k + m = m + (k + m) by omega]
  unfold guardedDigits
  rw [reflected_joinDigits, reflected_joinDigits, he]
  simp only [Nat.pow_add, Nat.mul_add]
  simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

theorem guardedDigits_bounded (d : Nat → Nat) (m k : Nat)
    (hd : ∀ i, i < m → d i ≤ 9) :
    ∀ i, i < m + k + m → guardedDigits d m k i ≤ 9 := by
  intro i hi
  unfold guardedDigits joinDigits nineComp
  split
  · exact hd i (by assumption)
  · split
    · exact Nat.le_refl 9
    · omega

theorem guardedDigits_leading (d : Nat → Nat) (m k : Nat) (hm : 0 < m)
    (hl : d (m - 1) ≤ 8) :
    0 < guardedDigits d m k (m + k + m - 1) := by
  simp only [guardedDigits, joinDigits, show ¬ m + k + m - 1 < m by omega, if_false,
    show m + k + m - 1 - m = k + m - 1 by omega,
    show ¬ k + m - 1 < k by omega,
    show k + m - 1 - k = m - 1 by omega, nineComp]
  omega

end X07GuardBridge

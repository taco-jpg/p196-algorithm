import P196.Dynamics.RepunitQuotients.OrdinaryBridge.Guard
import P196.Dynamics.RepunitQuotients.OrdinaryBridge.Exit

/-! Exact padded-reversal identities used by the universal three-addition rigidity proof. -/

namespace PaperX07Rigidity

open DecimalDigits ExactLengthResidues Lychrel196 X07GuardBridge

theorem reverse_value (d : Nat → Nat) (n : Nat) (hd : ∀ i, i < n → d i ≤ 9) :
    paddedReverse n (value d n) = value (reflected d n) n := by
  have hlt := value_lt_ten_pow d n hd
  have hv := paddedDigits_value (value d n) n hlt
  have hi := value_injective (paddedDigits (value d n)) d n
    (fun i _ => paddedDigits_bound _ i) hd hv
  unfold paddedReverse
  apply value_congr
  intro i hn
  exact hi (n - 1 - i) (by omega)

theorem reverse_involution (n x : Nat) (hx : x < 10 ^ n) :
    paddedReverse n (paddedReverse n x) = x := by
  change paddedReverse n (value (reflected (paddedDigits x) n) n) = x
  rw [reverse_value (reflected (paddedDigits x) n) n
    (fun i _ => paddedDigits_bound x (n - 1 - i))]
  have he : value (reflected (reflected (paddedDigits x) n) n) n = value (paddedDigits x) n := by
    apply value_congr
    intro i hi
    simp only [reflected, show n - 1 - (n - 1 - i) = i by omega]
  rw [he, paddedDigits_value x n hx]

theorem join_bounded (a b : Nat → Nat) (m n : Nat)
    (ha : ∀ i, i < m → a i ≤ 9) (hb : ∀ i, i < n → b i ≤ 9) :
    ∀ i, i < m + n → joinDigits a m b i ≤ 9 := by
  intro i hi
  unfold joinDigits
  split
  · exact ha i (by assumption)
  · exact hb (i - m) (by omega)

theorem reverse_blocks (m n a b : Nat) (ha : a < 10 ^ m) (hb : b < 10 ^ n) :
    paddedReverse (m + n) (a + 10 ^ m * b) =
      paddedReverse n b + 10 ^ n * paddedReverse m a := by
  let d := joinDigits (paddedDigits a) m (paddedDigits b)
  have hd : ∀ i, i < m + n → d i ≤ 9 :=
    join_bounded _ _ _ _ (fun i _ => paddedDigits_bound a i) (fun i _ => paddedDigits_bound b i)
  have hv : value d (m + n) = a + 10 ^ m * b := by
    rw [value_joinDigits, paddedDigits_value a m ha, paddedDigits_value b n hb]
  rw [← hv, reverse_value d (m + n) hd]
  exact reflected_joinDigits _ _ m n

theorem reverse_succ (n x : Nat) :
    paddedReverse (n + 1) x = paddedReverse n (x / 10) + (x % 10) * 10 ^ n := by
  unfold paddedReverse
  rw [reflected_value_shift]
  rfl

theorem reverse_zero (n : Nat) : paddedReverse n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [reverse_succ, ih]

theorem reverse_one (x : Nat) : paddedReverse 1 x = x % 10 := by
  rw [reverse_succ]
  simp [paddedReverse, value]

theorem reverse_complement (n x : Nat) (hx : x < 10 ^ n) :
    paddedReverse n (10 ^ n - 1 - x) + paddedReverse n x + 1 = 10 ^ n := by
  let d := paddedDigits x
  have hv := value_nineComp_add d n (fun i _ => paddedDigits_bound x i)
  rw [paddedDigits_value x n hx] at hv
  have he : value (nineComp d) n = 10 ^ n - 1 - x := by omega
  rw [← he, reverse_value (nineComp d) n (by intro i hi; unfold nineComp; omega)]
  exact reflected_nineComp_add d n (fun i _ => paddedDigits_bound x i)

theorem reverse_nines (n : Nat) : paddedReverse n (10 ^ n - 1) = 10 ^ n - 1 := by
  have h := reverse_complement n 0 (Nat.pow_pos (by omega))
  simp only [Nat.sub_zero, reverse_zero, Nat.add_zero] at h
  omega

theorem reverse_low_zeros (z n x : Nat) (hx : x < 10 ^ n) :
    paddedReverse (z + n) (10 ^ z * x) = paddedReverse n x := by
  have h := reverse_blocks z n 0 x (Nat.pow_pos (by omega)) hx
  simpa [reverse_zero] using h

theorem reverse_high_zeros (n z x : Nat) (hx : x < 10 ^ n) :
    paddedReverse (n + z) x = 10 ^ z * paddedReverse n x := by
  have h := reverse_blocks n z x 0 hx (Nat.pow_pos (by omega))
  simpa [reverse_zero] using h

theorem quotient_block_lt (m n x : Nat) (hx : x < 10 ^ (m + n)) : x / 10 ^ m < 10 ^ n := by
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr
  simpa [Nat.pow_add, Nat.mul_comm] using hx

/-- Equal low blocks yield reversed values differing only in the low complementary block. -/
theorem reverse_congr_bound (m n x y : Nat)
    (hx : x < 10 ^ (m + n)) (hy : y < 10 ^ (m + n)) (he : x % 10 ^ m = y % 10 ^ m) :
    paddedReverse (m + n) x < paddedReverse (m + n) y + 10 ^ n ∧
      paddedReverse (m + n) y < paddedReverse (m + n) x + 10 ^ n := by
  have hxp := reverse_blocks m n (x % 10 ^ m) (x / 10 ^ m)
    (Nat.mod_lt _ (Nat.pow_pos (by omega))) (quotient_block_lt m n x hx)
  have hyp := reverse_blocks m n (y % 10 ^ m) (y / 10 ^ m)
    (Nat.mod_lt _ (Nat.pow_pos (by omega))) (quotient_block_lt m n y hy)
  rw [Nat.mod_add_div] at hxp hyp
  rw [hxp, hyp, he]
  have hxl := paddedReverse_lt n (x / 10 ^ m)
  have hyl := paddedReverse_lt n (y / 10 ^ m)
  omega

/-- Subtracting one from a nonzero units digit changes just the reflected leading digit. -/
theorem reverse_predecessor_unit (n x : Nat) (hu : x % 10 ≠ 0) :
    paddedReverse (n + 1) (x - 1) + 10 ^ n = paddedReverse (n + 1) x := by
  have hq : (x - 1) / 10 = x / 10 := by omega
  have hr : (x - 1) % 10 + 1 = x % 10 := by omega
  rw [reverse_succ, reverse_succ, hq]
  have hm := congrArg (fun a => a * 10 ^ n) hr
  simp only [Nat.add_mul, Nat.one_mul] at hm
  omega

/-- The complete borrow across `z` trailing zeros, without a hidden no-zero hypothesis. -/
theorem reverse_predecessor_zeros (z n x : Nat) (hx : 0 < x)
    (hbound : x < 10 ^ (n + 1)) (hu : x % 10 ≠ 0) :
    paddedReverse (z + (n + 1)) (10 ^ z * x - 1) + 11 * 10 ^ n =
      paddedReverse (z + (n + 1)) (10 ^ z * x) + 10 ^ (z + (n + 1)) := by
  have hU : 0 < 10 ^ z := Nat.pow_pos (by omega)
  have he : 10 ^ z * x - 1 = (10 ^ z - 1) + 10 ^ z * (x - 1) := by
    have hm := congrArg (fun a => 10 ^ z * a) (Nat.sub_add_cancel (by omega : 1 ≤ x))
    simp only [Nat.mul_add, Nat.mul_one] at hm
    omega
  rw [he, reverse_blocks z (n + 1) (10 ^ z - 1) (x - 1) (by omega) (by omega),
    reverse_nines, reverse_low_zeros z (n + 1) x hbound]
  have hp := reverse_predecessor_unit n x hu
  have hm := congrArg (fun a => 10 ^ (n + 1) * a) (Nat.sub_add_cancel (by omega : 1 ≤ 10 ^ z))
  simp only [Nat.mul_add, Nat.mul_one] at hm
  have hepow : 10 ^ (z + (n + 1)) = 10 ^ (n + 1) * 10 ^ z := by
    rw [Nat.pow_add, Nat.mul_comm]
  rw [hepow]
  rw [Nat.pow_succ] at hm ⊢
  omega

theorem padded_leading_positive (n x : Nat) (hn : 0 < n)
    (hlo : 10 ^ (n - 1) ≤ x) (hhi : x < 10 ^ n) : 0 < paddedDigits x (n - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hv := paddedDigits_value x (j + 1) hhi
  have hb := value_lt_ten_pow (paddedDigits x) j (fun i _ => paddedDigits_bound x i)
  simp only [value] at hv
  change 10 ^ j ≤ x at hlo
  change 0 < paddedDigits x j
  by_cases hz : paddedDigits x j = 0
  · rw [hz, Nat.zero_mul, Nat.add_zero] at hv
    omega
  · omega

theorem reverse_canonical (n x : Nat) (hn : 0 < n)
    (hlo : 10 ^ (n - 1) ≤ x) (hhi : x < 10 ^ n) :
    reverse10 x = paddedReverse n x := by
  have hv := paddedDigits_value x n hhi
  have hr := reverse10_value (paddedDigits x) n (fun i _ => paddedDigits_bound x i)
    (Or.inr (padded_leading_positive n x hn hlo hhi))
  rwa [hv] at hr

/-- A canonical high block controls ordinary reversal even when either lower block has zeros. -/
theorem ordinary_reverse_three_blocks (m n k a b c : Nat)
    (ha : a < 10 ^ m) (hb : b < 10 ^ n) (hc : c < 10 ^ k)
    (hk : 0 < k) (hcl : 10 ^ (k - 1) ≤ c) :
    reverse10 (a + 10 ^ m * (b + 10 ^ n * c)) =
      paddedReverse k c + 10 ^ k * (paddedReverse n b + 10 ^ n * paddedReverse m a) := by
  let d := joinDigits (paddedDigits a) m (joinDigits (paddedDigits b) n (paddedDigits c))
  have hd : ∀ i, i < m + (n + k) → d i ≤ 9 :=
    join_bounded _ _ _ _ (fun i _ => paddedDigits_bound a i)
      (join_bounded _ _ _ _ (fun i _ => paddedDigits_bound b i) (fun i _ => paddedDigits_bound c i))
  have hv : value d (m + (n + k)) = a + 10 ^ m * (b + 10 ^ n * c) := by
    rw [value_joinDigits, value_joinDigits, paddedDigits_value a m ha,
      paddedDigits_value b n hb, paddedDigits_value c k hc]
  have hl : 0 < d (m + (n + k) - 1) := by
    have hp := padded_leading_positive k c hk hcl hc
    simpa only [d, joinDigits, show ¬ m + (n + k) - 1 < m by omega, if_false,
      show m + (n + k) - 1 - m = n + k - 1 by omega,
      show ¬ n + k - 1 < n by omega, if_false,
      show n + k - 1 - n = k - 1 by omega] using hp
  have hr := reverse10_value d (m + (n + k)) hd (Or.inr hl)
  rw [hv] at hr
  rw [hr]
  change value (reflected (joinDigits _ m _) (m + (n + k))) (m + (n + k)) = _
  rw [reflected_joinDigits, reflected_joinDigits]
  simp only [paddedReverse, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]
  ac_rfl

end PaperX07Rigidity

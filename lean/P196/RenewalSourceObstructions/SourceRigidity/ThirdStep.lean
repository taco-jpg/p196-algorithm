import P196.RenewalSourceObstructions.SourceRigidity.Padded
import P196.RenewalSourceObstructions.SourceRigidity.Arithmetic

/-!
# The actual third addition in the X07 return classification

Canonical high blocks determine the ordinary (unpadded) reversal. The lower
two blocks retain their full width, including zeros. All subtraction in the
return equation is then interpreted over integers.
-/

namespace PaperX07Rigidity.ThirdStep

open Lychrel196 X07GuardBridge

def headScale (a : Nat) : Nat := if a < 10 then 10 else 100

def headReverse (a : Nat) : Nat := if a < 10 then a else 1

def blockNumber (h a b c : Nat) : Nat :=
  a * 10 ^ h * 10 ^ h + b * 10 ^ h + (10 ^ h - c)

def J (h a b c : Nat) : Int :=
  ((a : Int) + headScale a) * (10 ^ h : Nat) + b + 1 - headScale a -
    (headScale a : Int) * paddedReverse h (c - 1)

def G (h a b c : Nat) : Int :=
  (c : Int) - headReverse a - (headScale a : Int) * paddedReverse h b

/-- The leading block is reversed at its actual width, one or two digits. -/
theorem actual_reverse (h a b c : Nat)
    (ha0 : 1 ≤ a) (ha10 : a ≤ 10) (hb : b < 10 ^ h)
    (hc0 : 0 < c) (hc : c < 10 ^ h) :
    reverse10 (blockNumber h a b c) = headReverse a + headScale a *
      (paddedReverse h b + 10 ^ h * paddedReverse h (10 ^ h - c)) := by
  have hlow : 10 ^ h - c < 10 ^ h := by omega
  have he : blockNumber h a b c = (10 ^ h - c) + 10 ^ h * (b + 10 ^ h * a) := by
    simp only [blockNumber, Nat.mul_add]
    ac_rfl
  rw [he]
  by_cases ha : a < 10
  · have hr := ordinary_reverse_three_blocks h h 1 (10 ^ h - c) b a hlow hb
      (by simpa using ha) (by decide) (by simpa using ha0)
    rw [hr, reverse_one, Nat.mod_eq_of_lt ha]
    simp only [headReverse, headScale, ha, if_true]
  · have haeq : a = 10 := by omega
    subst a
    have hr := ordinary_reverse_three_blocks h h 2 (10 ^ h - c) b 10 hlow hb
      (by decide) (by decide) (by decide)
    rw [hr]
    have hr10 : paddedReverse 2 10 = 1 := by
      rw [reverse_succ, reverse_one]
    rw [hr10]
    rfl

/-- Exact ordinary reverse-and-add, including the complement borrow in the low block. -/
theorem actual_third_step (h a b c : Nat)
    (ha0 : 1 ≤ a) (ha10 : a ≤ 10) (hb : b < 10 ^ h)
    (hc0 : 0 < c) (hc : c < 10 ^ h) :
    (step (blockNumber h a b c) : Int) = (10 ^ h : Nat) * J h a b c - G h a b c := by
  have hr := actual_reverse h a b c ha0 ha10 hb hc0 hc
  have hcomp := reverse_complement h (c - 1) (by omega)
  have he : 10 ^ h - 1 - (c - 1) = 10 ^ h - c := by omega
  rw [he] at hcomp
  have hcompI : (paddedReverse h (10 ^ h - c) : Int) + paddedReverse h (c - 1) + 1 =
      (10 ^ h : Nat) := congrArg Int.ofNat hcomp
  have hmul := congrArg (fun x : Int => (headScale a : Int) * (10 ^ h : Nat) * x) hcompI
  rw [step, hr]
  simp only [blockNumber, J, G, Int.ofNat_add, Int.ofNat_mul,
    Int.ofNat_sub (by omega : c ≤ 10 ^ h)]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at hmul ⊢
  omega

/-- The integer return parameter is extracted from the actual value equality. -/
theorem return_parameter (H T Q j g W : Int)
    (hstep : W = H * j - g) (hreturn : W = (H * T - 1) * Q) :
    ∃ r : Int, Q = g + r * H ∧ T * Q = j + r := by
  refine ⟨T * Q - j, ?_, by omega⟩
  simp only [Int.sub_mul, Int.one_mul] at hreturn ⊢
  simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at hstep hreturn ⊢
  omega

theorem head_residues (a : Nat) (ha : a ≤ 10) :
    headScale a % 10 = 0 ∧ headScale a % 9 = 1 ∧ headReverse a % 9 = a % 9 := by
  by_cases h : a < 10
  · simp [headScale, headReverse, h]
  · have he : a = 10 := by omega
    subst a
    decide

theorem block_number_balance (h a b c : Nat) (hc : c ≤ 10 ^ h) :
    blockNumber h a b c + c = a * 10 ^ h * 10 ^ h + b * 10 ^ h + 10 ^ h := by
  unfold blockNumber
  omega

/-- Divisibility of the actual second state forces the charge of the subtracted block. -/
theorem G_mod9 (h a b c : Nat) (ha : a ≤ 10) (hb : b < 10 ^ h)
    (hc : c ≤ 10 ^ h) (hZ : blockNumber h a b c % 9 = 0) : G h a b c % 9 = 1 := by
  obtain ⟨ht10, ht9, har9⟩ := head_residues a ha
  have hr9 := paddedReverse_mod9 h b hb
  have hbalance := block_number_balance h a b c hc
  have hm := congrArg (fun x : Nat => x % 9) hbalance
  simp only [Nat.add_mod, Nat.mul_mod, ten_pow_mod9, hZ,
    Nat.mul_one, Nat.zero_add, Nat.mod_mod] at hm
  have htI : (headScale a : Int) % 9 = 1 := by omega
  have haI : (headReverse a : Int) % 9 = (a : Int) % 9 := by omega
  have hrI : (paddedReverse h b : Int) % 9 = (b : Int) % 9 := by omega
  simp only [G, Int.sub_emod, Int.mul_emod, Int.emod_emod, htI, haI, hrI,
    Int.one_mul]
  omega

theorem ten_pow_mod10 (h : Nat) (hh : 0 < h) : 10 ^ h % 10 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  simp [Nat.pow_succ, Nat.mul_mod]

/-- The units residue of the high return block is unaffected by padded reversal. -/
theorem J_mod10 (h a b c : Nat) (hh : 0 < h) (ha : a ≤ 10) :
    J h a b c % 10 = ((b : Int) + 1) % 10 := by
  have hH := ten_pow_mod10 h hh
  have ht := (head_residues a ha).1
  have hHI : ((10 ^ h : Nat) : Int) % 10 = 0 := by omega
  have htI : (headScale a : Int) % 10 = 0 := by omega
  simp only [J, Int.add_emod, Int.sub_emod, Int.mul_emod, Int.emod_emod,
    hHI, htI, Int.mul_zero, Int.zero_mul, Int.zero_emod,
    Int.zero_add, Int.sub_zero]

/-- Both carry congruences follow from the return equations, without guessing the carry. -/
theorem parameter_residues (H T Q j g r s : Int)
    (hH9 : H % 9 = 1) (hQ9 : Q % 9 = 2) (hg9 : g % 9 = 1)
    (hj10 : j % 10 = (s + 1) % 10) (hT10 : T % 10 = 0)
    (hQ : Q = g + r * H) (hTQ : T * Q = j + r) :
    r % 9 = 1 ∧ r % 10 = (-1 - s) % 10 := by
  have h9 := congrArg (fun x : Int => x % 9) hQ
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod,
    hQ9, hg9, hH9, Int.mul_one] at h9
  have h10 := congrArg (fun x : Int => x % 10) hTQ
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod,
    hT10, hj10, Int.zero_mul, Int.zero_emod] at h10
  constructor <;> omega

/-- A genuine guarded return after the third addition supplies the scalar carry interface. -/
theorem actual_return_parameters (h a b c T Q : Nat)
    (hh : 0 < h) (ha0 : 1 ≤ a) (ha10 : a ≤ 10) (hb : b < 10 ^ h)
    (hc0 : 0 < c) (hc : c < 10 ^ h)
    (hT : 0 < T) (hT10 : T % 10 = 0) (hQ9 : Q % 9 = 2)
    (hZ9 : blockNumber h a b c % 9 = 0)
    (hreturn : step (blockNumber h a b c) = (10 ^ h * T - 1) * Q) :
    ∃ r : Int,
      (Q : Int) = G h a b c + r * (10 ^ h : Nat) ∧
      (T : Int) * Q = J h a b c + r ∧
      r % 9 = 1 ∧ r % 10 = (-1 - (b : Int)) % 10 := by
  have hHT : 1 ≤ 10 ^ h * T := Nat.mul_pos (Nat.pow_pos (by decide)) hT
  have hret : (step (blockNumber h a b c) : Int) =
      (((10 ^ h : Nat) : Int) * T - 1) * Q := by
    rw [hreturn, Int.ofNat_mul, Int.ofNat_sub hHT]
    simp only [Int.ofNat_mul, Int.ofNat_one]
  obtain ⟨r, hQr, hTQr⟩ := return_parameter (10 ^ h : Nat) T Q (J h a b c) (G h a b c)
    (step (blockNumber h a b c)) (actual_third_step h a b c ha0 ha10 hb hc0 hc) hret
  have hH9 := ten_pow_mod9 h
  have hH9I : ((10 ^ h : Nat) : Int) % 9 = 1 := by omega
  have hQ9I : (Q : Int) % 9 = 2 := by omega
  have hT10I : (T : Int) % 10 = 0 := by omega
  have hr := parameter_residues (10 ^ h : Nat) T Q (J h a b c) (G h a b c) r b
    hH9I hQ9I (G_mod9 h a b c ha10 hb (by omega) hZ9)
    (J_mod10 h a b c hh ha10) hT10I hQr hTQr
  exact ⟨r, hQr, hTQr, hr⟩

/-- The exact block formula bounds the actual value by its leading width. -/
theorem actual_step_width_bound (h a b c : Nat)
    (ha0 : 1 ≤ a) (ha10 : a ≤ 10) (hb : b < 10 ^ h)
    (hc0 : 0 < c) (hc : c < 10 ^ h) :
    (step (blockNumber h a b c) : Int) <
      ((a : Int) + headScale a + 1) * (10 ^ h : Nat) * (10 ^ h : Nat) := by
  have hH0 : 0 ≤ ((10 ^ h : Nat) : Int) := by omega
  have hrb := paddedReverse_lt h b
  have hrc0 : 0 ≤ (paddedReverse h (c - 1) : Int) := by omega
  have ht0 : 0 ≤ (headScale a : Int) := by omega
  have ht_ar : (headReverse a : Int) ≤ headScale a := by
    by_cases ha : a < 10
    · simp only [headReverse, headScale, ha, if_true]
      omega
    · simp only [headReverse, headScale, ha, if_false]
      decide
  have hrc := Int.mul_nonneg ht0 hrc0
  have hJ : J h a b c ≤ ((a : Int) + headScale a + 1) * (10 ^ h : Nat) - headScale a := by
    simp only [J, Int.add_mul, Int.one_mul]
    omega
  have hJH := Int.mul_le_mul_of_nonneg_left hJ hH0
  have hrbI : (paddedReverse h b : Int) ≤ (10 ^ h : Nat) - 1 := by omega
  have hrbmul := Int.mul_le_mul_of_nonneg_left hrbI ht0
  have hW := actual_third_step h a b c ha0 ha10 hb hc0 hc
  simp only [G] at hW
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one,
    Int.one_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at hJH hrbmul hW ⊢
  omega

theorem one_digit_step_bound (h a b c : Nat)
    (ha0 : 1 ≤ a) (ha : a < 10) (hb : b < 10 ^ h)
    (hc0 : 0 < c) (hc : c < 10 ^ h) :
    (step (blockNumber h a b c) : Int) <
      20 * (10 ^ h : Nat) * (10 ^ h : Nat) := by
  have hw := actual_step_width_bound h a b c ha0 (by omega) hb hc0 hc
  simp only [headScale, ha, if_true] at hw
  change (step (blockNumber h a b c) : Int) <
    ((a : Int) + 10 + 1) * (10 ^ h : Nat) * (10 ^ h : Nat) at hw
  have hmul := Int.mul_le_mul_of_nonneg_right (show (a : Int) + 10 + 1 ≤ 20 by omega)
    (show 0 ≤ ((10 ^ h : Nat) : Int) * (10 ^ h : Nat) from Int.mul_nonneg (by omega) (by omega))
  simp only [Int.mul_assoc] at hw ⊢
  omega

theorem two_digit_step_bound (h b c : Nat) (hb : b < 10 ^ h)
    (hc0 : 0 < c) (hc : c < 10 ^ h) :
    (step (blockNumber h 10 b c) : Int) <
      111 * (10 ^ h : Nat) * (10 ^ h : Nat) := by
  exact actual_step_width_bound h 10 b c (by decide) (by decide) hb hc0 hc

theorem all_heads_step_bound (h a b c : Nat)
    (ha0 : 1 ≤ a) (ha10 : a ≤ 10) (hb : b < 10 ^ h)
    (hc0 : 0 < c) (hc : c < 10 ^ h) :
    (step (blockNumber h a b c) : Int) <
      111 * (10 ^ h : Nat) * (10 ^ h : Nat) := by
  by_cases ha : a < 10
  · have hw := one_digit_step_bound h a b c ha0 ha hb hc0 hc
    have hsq := Int.mul_nonneg (show 0 ≤ ((10 ^ h : Nat) : Int) by omega)
      (show 0 ≤ ((10 ^ h : Nat) : Int) by omega)
    simp only [Int.mul_assoc] at hw ⊢
    omega
  · have he : a = 10 := by omega
    subst a
    exact two_digit_step_bound h b c hb hc0 hc

private theorem square_product (H k : Int) : H * (H * k) = k * (H * H) := by
  ac_rfl

theorem quotient_lt_three (H T Q W : Int) (hH : 100 ≤ H) (hT : 10 ≤ T)
    (hW : W < 20 * H * H) (hreturn : W = (H * T - 1) * Q) : Q < 3 * H := by
  by_cases hQ : Q < 3 * H
  · exact hQ
  · have hHT := Int.mul_le_mul_of_nonneg_left hT (show 0 ≤ H by omega)
    have hd : 0 ≤ H * T - 1 := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left (show 3 * H ≤ Q by omega) hd
    have h2 := Int.mul_le_mul_of_nonneg_right (show 10 * H - 1 ≤ H * T - 1 by omega)
      (show 0 ≤ 3 * H by omega)
    have hp := Int.mul_pos (show 0 < H by omega) (show 0 < 10 * H - 3 by omega)
    rw [← hreturn] at h1
    have hlo : (10 * H - 1) * (3 * H) ≤ W := Int.le_trans h2 h1
    simp [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at hlo hp hW
    rw [square_product] at hlo hp hW
    omega

theorem quotient_lt_two (H T Q W : Int) (hH : 100 ≤ H) (hT : 100 ≤ T)
    (hW : W < 111 * H * H) (hreturn : W = (H * T - 1) * Q) : Q < 2 * H := by
  by_cases hQ : Q < 2 * H
  · exact hQ
  · have hHT := Int.mul_le_mul_of_nonneg_left hT (show 0 ≤ H by omega)
    have hd : 0 ≤ H * T - 1 := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left (show 2 * H ≤ Q by omega) hd
    have h2 := Int.mul_le_mul_of_nonneg_right (show 100 * H - 1 ≤ H * T - 1 by omega)
      (show 0 ≤ 2 * H by omega)
    have hp := Int.mul_pos (show 0 < H by omega) (show 0 < 89 * H - 2 by omega)
    rw [← hreturn] at h1
    have hlo : (100 * H - 1) * (2 * H) ≤ W := Int.le_trans h2 h1
    simp [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at hlo hp hW
    rw [square_product] at hlo hp hW
    omega

theorem return_value_int (h a b c T Q : Nat) (hT : 0 < T)
    (hreturn : step (blockNumber h a b c) = (10 ^ h * T - 1) * Q) :
    (step (blockNumber h a b c) : Int) = (((10 ^ h : Nat) : Int) * T - 1) * Q := by
  have hHT : 1 ≤ 10 ^ h * T := Nat.mul_pos (Nat.pow_pos (by decide)) hT
  rw [hreturn, Int.ofNat_mul, Int.ofNat_sub hHT]
  simp only [Int.ofNat_mul, Int.ofNat_one]

theorem one_digit_quotient_bound (h a b c T Q : Nat) (hh : 2 ≤ h)
    (ha0 : 1 ≤ a) (ha : a < 10) (hb : b < 10 ^ h)
    (hc0 : 0 < c) (hc : c < 10 ^ h) (hT : 10 ≤ T)
    (hreturn : step (blockNumber h a b c) = (10 ^ h * T - 1) * Q) :
    (Q : Int) < 3 * (10 ^ h : Nat) := by
  have hH := Nat.pow_le_pow_right (by decide : 0 < 10) hh
  apply quotient_lt_three (10 ^ h : Nat) T Q (step (blockNumber h a b c))
    (by omega) (by omega) (one_digit_step_bound h a b c ha0 ha hb hc0 hc)
    (return_value_int h a b c T Q (by omega) hreturn)

theorem large_jump_quotient_bound (h a b c T Q : Nat) (hh : 2 ≤ h)
    (ha0 : 1 ≤ a) (ha10 : a ≤ 10) (hb : b < 10 ^ h)
    (hc0 : 0 < c) (hc : c < 10 ^ h) (hT : 100 ≤ T)
    (hreturn : step (blockNumber h a b c) = (10 ^ h * T - 1) * Q) :
    (Q : Int) < 2 * (10 ^ h : Nat) := by
  have hH := Nat.pow_le_pow_right (by decide : 0 < 10) hh
  apply quotient_lt_two (10 ^ h : Nat) T Q (step (blockNumber h a b c))
    (by omega) (by omega) (all_heads_step_bound h a b c ha0 ha10 hb hc0 hc)
    (return_value_int h a b c T Q (by omega) hreturn)

theorem two_digit_quotient_bound (h b c T Q : Nat) (hh : 2 ≤ h)
    (hb : b < 10 ^ h) (hc0 : 0 < c) (hc : c < 10 ^ h)
    (hT : T = 10 ∨ 100 ≤ T) (hguard : Q < 10 ^ h * T)
    (hreturn : step (blockNumber h 10 b c) = (10 ^ h * T - 1) * Q) :
    (Q : Int) < 10 * (10 ^ h : Nat) := by
  rcases hT with hT | hT
  · rw [hT, Nat.mul_comm] at hguard
    omega
  · have hQ := large_jump_quotient_bound h 10 b c T Q hh (by decide) (by decide)
      hb hc0 hc hT hreturn
    omega

/-- When the final block ends in nine, ordinary reversal has the required large head. -/
theorem two_digit_unit_one_step_lower (h b c : Nat) (hh : 0 < h)
    (hb : b < 10 ^ h) (hc0 : 0 < c) (hc : c < 10 ^ h) (hc10 : c % 10 = 1) :
    100 * (10 ^ h : Nat) * (10 ^ h : Nat) ≤ (step (blockNumber h 10 b c) : Int) := by
  have hH10 := ten_pow_mod10 h hh
  have hlow10 : (10 ^ h - c) % 10 = 9 := by omega
  have hrev := reverse_succ (h - 1) (10 ^ h - c)
  rw [show h - 1 + 1 = h by omega, hlow10] at hrev
  have hpow : 10 ^ h = 10 ^ (h - 1) * 10 := by
    conv => lhs; rw [show h = h - 1 + 1 by omega, Nat.pow_succ]
  have hrlo : 9 * (10 ^ h : Nat) ≤ 10 * paddedReverse h (10 ^ h - c) := by omega
  have hrI : 9 * ((10 ^ h : Nat) : Int) ≤ 10 * (paddedReverse h (10 ^ h - c) : Int) := by omega
  have hrmul : 90 * (((10 ^ h : Nat) : Int) * (10 ^ h : Nat)) ≤
      100 * (10 ^ h : Nat) * (paddedReverse h (10 ^ h - c) : Int) := by
    have hm := Int.mul_le_mul_of_nonneg_left hrI (show 0 ≤ 10 * ((10 ^ h : Nat) : Int) by omega)
    have he1 : (10 * ((10 ^ h : Nat) : Int)) * (9 * (10 ^ h : Nat)) =
        (10 * 9) * (((10 ^ h : Nat) : Int) * (10 ^ h : Nat)) := by ac_rfl
    have he2 : (10 * ((10 ^ h : Nat) : Int)) *
        (10 * (paddedReverse h (10 ^ h - c) : Int)) =
        (10 * 10) * (((10 ^ h : Nat) : Int) * paddedReverse h (10 ^ h - c)) := by ac_rfl
    rw [he1, he2] at hm
    change 90 * (((10 ^ h : Nat) : Int) * (10 ^ h : Nat)) ≤
      100 * (((10 ^ h : Nat) : Int) * paddedReverse h (10 ^ h - c)) at hm
    simpa only [Int.mul_assoc] using hm
  have hbr := Int.mul_nonneg (show 0 ≤ (b : Int) by omega)
    (show 0 ≤ ((10 ^ h : Nat) : Int) by omega)
  rw [step, actual_reverse h 10 b c (by decide) (by decide) hb hc0 hc]
  simp only [headScale, headReverse, show ¬ (10 : Nat) < 10 by decide, if_false,
    blockNumber, Int.ofNat_add, Int.ofNat_mul, Int.ofNat_sub (by omega : c ≤ 10 ^ h)]
  change 100 * ((10 ^ h : Nat) : Int) * (10 ^ h : Nat) ≤
    10 * (10 ^ h : Nat) * (10 ^ h : Nat) + (b : Int) * (10 ^ h : Nat) +
      (((10 ^ h : Nat) : Int) - c) +
      (1 + 100 * ((paddedReverse h b : Int) +
        (10 ^ h : Nat) * (paddedReverse h (10 ^ h - c) : Int)))
  simp only [Int.mul_add, Int.mul_assoc] at hrmul ⊢
  omega

private theorem excludes_jump_ten (H Q W : Int) (hH : 1 ≤ H)
    (hQ : Q < 10 * H) (hW : 100 * H * H ≤ W)
    (hreturn : W = (H * 10 - 1) * Q) : False := by
  have hm := Int.mul_lt_mul_of_pos_left hQ (show 0 < H * 10 - 1 by omega)
  rw [← hreturn] at hm
  have he : (H * 10 - 1) * (10 * H) = 100 * (H * H) - 10 * H := by
    simp [Int.mul_sub, Int.sub_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  rw [he] at hm
  simp only [Int.mul_assoc] at hW
  omega

/-- The exceptional two-digit source forces a jump of at least two decimal exponents. -/
theorem two_digit_unit_one_jump (h b c T Q : Nat) (hh : 0 < h)
    (hb : b < 10 ^ h) (hc0 : 0 < c) (hc : c < 10 ^ h) (hc10 : c % 10 = 1)
    (hT : T = 10 ∨ 100 ≤ T) (hguard : Q < 10 ^ h * T)
    (hreturn : step (blockNumber h 10 b c) = (10 ^ h * T - 1) * Q) :
    100 ≤ T := by
  rcases hT with hT | hT
  · have hret := return_value_int h 10 b c T Q (by omega) hreturn
    rw [hT] at hret hguard
    have hH := Nat.pow_pos (by decide : 0 < 10) (n := h)
    have hlow := two_digit_unit_one_step_lower h b c hh hb hc0 hc hc10
    have hQI : (Q : Int) < 10 * (10 ^ h : Nat) := by omega
    exact False.elim (excludes_jump_ten (10 ^ h : Nat) Q (step (blockNumber h 10 b c))
      (by omega) hQI hlow hret)
  · exact hT

theorem two_digit_unit_one_quotient_bound (h b c T Q : Nat) (hh : 2 ≤ h)
    (hb : b < 10 ^ h) (hc0 : 0 < c) (hc : c < 10 ^ h) (hc10 : c % 10 = 1)
    (hT : T = 10 ∨ 100 ≤ T) (hguard : Q < 10 ^ h * T)
    (hreturn : step (blockNumber h 10 b c) = (10 ^ h * T - 1) * Q) :
    (Q : Int) < 2 * (10 ^ h : Nat) := by
  exact large_jump_quotient_bound h 10 b c T Q hh (by decide) (by decide) hb hc0 hc
    (two_digit_unit_one_jump h b c T Q (by omega) hb hc0 hc hc10 hT hguard hreturn) hreturn

#print axioms actual_reverse
#print axioms actual_third_step
#print axioms actual_return_parameters
#print axioms one_digit_quotient_bound
#print axioms two_digit_quotient_bound
#print axioms two_digit_unit_one_step_lower
#print axioms two_digit_unit_one_jump
#print axioms two_digit_unit_one_quotient_bound

end PaperX07Rigidity.ThirdStep

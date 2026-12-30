import P196.RenewalSourceObstructions.SourceRigidity.UReversal

/-! Exact signed mirror differences after stripping an actual padded outer digit pair. -/

namespace PaperX07SecondDivisors

open X07GuardBridge PaperX07Rigidity

def difference (n x : Nat) : Int := (paddedReverse n x : Int) - (x : Int)

theorem difference_bounds (n x : Nat) (hx : x < 10 ^ n) :
    -(10 ^ n : Nat) < difference n x ∧ difference n x < (10 ^ n : Nat) := by
  have hr := paddedReverse_lt n x
  unfold difference
  constructor <;> omega

theorem difference_reverse (n x : Nat) (hx : x < 10 ^ n) :
    difference n (paddedReverse n x) = -difference n x := by
  unfold difference
  rw [reverse_involution n x hx]
  omega

theorem three_padded_blocks (m a v b : Nat)
    (ha : a < 10) (hv : v < 10 ^ m) (hb : b < 10) :
    paddedReverse (m + 2) (a + 10 * (v + 10 ^ m * b)) =
      b + 10 * (paddedReverse m v + 10 ^ m * a) := by
  have hpow : 10 ^ (m + 1) = 10 * 10 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hmult := Nat.mul_le_mul_left (10 ^ m) (show b ≤ 9 by omega)
  have hhigh : v + 10 ^ m * b < 10 ^ (m + 1) := by
    rw [hpow]
    omega
  have hr := reverse_blocks 1 (m + 1) a (v + 10 ^ m * b) (by simpa using ha) hhigh
  have hi := reverse_blocks m 1 v b hv (by simpa using hb)
  simp only [Nat.pow_one, reverse_one, Nat.mod_eq_of_lt hb] at hi
  rw [show 1 + (m + 1) = m + 2 by omega, Nat.pow_one, hi, reverse_one,
    Nat.mod_eq_of_lt ha, hpow] at hr
  rw [hr]
  simp only [Nat.mul_add, Nat.mul_assoc]
  ac_rfl

/-- The signed coefficient of the outer pair is units digit minus leading digit. -/
theorem difference_outer_blocks (m a v b : Nat)
    (ha : a < 10) (hv : v < 10 ^ m) (hb : b < 10) :
    difference (m + 2) (a + 10 * (v + 10 ^ m * b)) =
      ((a : Int) - (b : Int)) * ((10 ^ (m + 1) : Nat) - (1 : Int)) +
        10 * difference m v := by
  unfold difference
  rw [three_padded_blocks m a v b ha hv hb, Nat.pow_succ]
  simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.add_mul,
    Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc]
  simp only [show ((10 : Nat) : Int) = (10 : Int) from rfl]
  have h1 : (a : Int) * ((10 ^ m : Nat) * (10 : Int)) =
      10 * ((10 ^ m : Nat) * (a : Int)) := by ac_rfl
  have h2 : (b : Int) * ((10 ^ m : Nat) * (10 : Int)) =
      10 * ((10 ^ m : Nat) * (b : Int)) := by ac_rfl
  rw [h1, h2]
  omega

/-- Every padded word, including zero outer digits, has this literal outer/inner split. -/
theorem outer_digits (m x : Nat) (hx : x < 10 ^ (m + 2)) :
    ∃ a v b, a < 10 ∧ v < 10 ^ m ∧ b < 10 ∧
      x = a + 10 * (v + 10 ^ m * b) ∧
      difference (m + 2) x =
        ((a : Int) - (b : Int)) * ((10 ^ (m + 1) : Nat) - (1 : Int)) +
          10 * difference m v := by
  let a := x % 10
  let v := x / 10 % 10 ^ m
  let b := x / 10 / 10 ^ m
  have ha : a < 10 := Nat.mod_lt _ (by omega)
  have hv : v < 10 ^ m := Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hq : x / 10 < 10 ^ (m + 1) := by
    have h := quotient_block_lt 1 (m + 1) x (by
      simpa only [show 1 + (m + 1) = m + 2 by omega] using hx)
    simpa only [Nat.pow_one] using h
  have hb : b < 10 := by
    have hs := quotient_block_lt m 1 (x / 10) hq
    simpa only [Nat.pow_one] using hs
  have he : x = a + 10 * (v + 10 ^ m * b) := by
    have h1 := Nat.mod_add_div x 10
    have h2 := Nat.mod_add_div (x / 10) (10 ^ m)
    dsimp [a, v, b]
    rw [h2]
    exact h1.symm
  refine ⟨a, v, b, ha, hv, hb, he, ?_⟩
  rw [he]
  exact difference_outer_blocks m a v b ha hv hb

private theorem outer_positive (L M e D E f : Int)
    (hLM : L = 10 * M) (hM : 0 < M) (heLo : -9 ≤ e) (heHi : e ≤ 9)
    (hElo : -M < E) (hEhi : E < M) (hD : D = e * (L - 1) + 10 * E)
    (hD0 : 0 < D) (hf0 : 1 ≤ f) (hf9 : f ≤ 9) (hmod : D % 10 = f) :
    e = 10 - f ∧ (e - 1) * L < D ∧ D < (e + 1) * L := by
  have hL0 : 0 < L - 1 := by omega
  have hprod : (e * (L - 1)) % 10 = (-e) % 10 := by
    have hl : (L - 1) % 10 = 9 := by omega
    rw [Int.mul_emod, hl]
    omega
  have heMod : (-e) % 10 = f := by
    have hm := congrArg (fun x : Int => x % 10) hD
    simp only [Int.add_emod, hprod, Int.mul_emod, Int.emod_emod] at hm
    omega
  have he0 : 0 < e := by
    by_cases hp : 0 < e
    · exact hp
    · have heNeg : e ≤ -1 := by omega
      have hm := Int.mul_le_mul_of_nonneg_right heNeg (show 0 ≤ L - 1 by omega)
      have hE : 10 * E ≤ L - 10 := by omega
      omega
  refine ⟨by omega, ?_, ?_⟩
  all_goals simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at hD ⊢
  all_goals omega

/-- A positive difference with nonzero final digit determines the outer pair and its sharp bounds. -/
theorem positive_difference_outer (m x f : Nat) (hx : x < 10 ^ (m + 2))
    (hD : 0 < difference (m + 2) x) (hf0 : 1 ≤ f) (hf9 : f ≤ 9)
    (hf : difference (m + 2) x % 10 = (f : Int)) :
    ∃ v, v < 10 ^ m ∧
      difference (m + 2) x = (10 - (f : Int)) * ((10 ^ (m + 1) : Nat) - (1 : Int)) +
        10 * difference m v ∧
      (9 - (f : Int)) * (10 ^ (m + 1) : Nat) < difference (m + 2) x ∧
      difference (m + 2) x < (11 - (f : Int)) * (10 ^ (m + 1) : Nat) := by
  obtain ⟨a, v, b, ha, hv, hb, _, he⟩ := outer_digits m x hx
  obtain ⟨hElo, hEhi⟩ := difference_bounds m v hv
  have hpow : ((10 ^ (m + 1) : Nat) : Int) = 10 * (10 ^ m : Nat) := by
    rw [Nat.pow_succ, Int.natCast_mul]
    omega
  have hM : 0 < 10 ^ m := Nat.pow_pos (by omega)
  obtain ⟨hcoef, hlo, hhi⟩ := outer_positive (10 ^ (m + 1) : Nat) (10 ^ m : Nat)
    ((a : Int) - (b : Int)) (difference (m + 2) x) (difference m v) f
    hpow (by omega) (by omega) (by omega) hElo hEhi he hD (by omega) (by omega) hf
  rw [hcoef] at he hlo hhi
  have hleft : 10 - (f : Int) - 1 = 9 - (f : Int) := by omega
  have hright : 10 - (f : Int) + 1 = 11 - (f : Int) := by omega
  rw [hleft] at hlo
  rw [hright] at hhi
  exact ⟨v, hv, he, hlo, hhi⟩

/-- The all-width lower bound used to force the second-step exponent increment to one. -/
theorem source_delta_lower (h A : Nat) (hA : A < 10 ^ h)
    (hless : A < paddedReverse h A) (hf : (paddedReverse h A - A) % 10 = 5) :
    4 * 10 ^ h < 10 * (paddedReverse h A - A) := by
  have hδ0 : 0 < paddedReverse h A - A := by omega
  have hw := (mirror_difference_width h A 0 (paddedReverse h A - A) hA hless hδ0 (by simp)).1
  have hwidth : h - 2 + 2 = h := by omega
  have hD : ((paddedReverse h A - A : Nat) : Int) = difference h A := by
    unfold difference
    omega
  obtain ⟨v, hv, he, hlo, hhi⟩ := positive_difference_outer (h - 2) A 5
    (by simpa only [hwidth] using hA) (by rw [hwidth]; omega)
    (by decide) (by decide) (by rw [hwidth]; omega)
  rw [hwidth, show h - 2 + 1 = h - 1 by omega] at hlo
  have hlNat : 4 * 10 ^ (h - 1) < paddedReverse h A - A := by omega
  have hmul := Nat.mul_lt_mul_of_pos_left hlNat (by decide : 0 < 10)
  have hH := ten_power_split h 1 (by omega)
  simp only [Nat.pow_one] at hH
  rw [hH]
  omega

end PaperX07SecondDivisors

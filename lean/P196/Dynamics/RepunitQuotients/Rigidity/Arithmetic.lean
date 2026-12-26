import Std

/-!
# Scalar elimination for X07 three-addition return rigidity

The hypotheses in this file are the integer equations and digit bounds derived
from actual padded reversals in sections 4--5 of reports/dynamics/repunit-quotients/repunit-quotient-eleven-step-exponent-doubling.md. These
lemmas are internal arithmetic components; they do not themselves assert that
an ordinary reverse-and-add orbit supplies those hypotheses.
-/

namespace PaperX07Rigidity.Arithmetic

private theorem cancel_lt_right {a b c : Int} (hc : 0 < c)
    (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hm := Int.mul_le_mul_of_nonneg_right (show b ≤ a by omega)
      (show 0 ≤ c by omega)
    omega

/-- Section 4: a one-digit leading block forces the carry parameter and units digit. -/
theorem one_digit_head (H Q c a rb s r : Int)
    (hH : 100 ≤ H) (_hc0 : 0 < c) (hcH : c < H)
    (ha0 : 1 ≤ a) (ha9 : a ≤ 9) (hrb0 : 0 ≤ rb) (hrbH : rb < H)
    (hs0 : 0 ≤ s) (hs9 : s ≤ 9) (hsrb : s * H ≤ 10 * rb)
    (hQ0 : 0 < Q) (hQH : Q < 3 * H)
    (hQ : Q = c - a - 10 * rb + r * H)
    (hr9 : r % 9 = 1) (hr10 : r % 10 = (-1 - s) % 10) :
    r = 10 ∧ s = 9 := by
  have hrlo : -1 < r := cancel_lt_right (by omega : 0 < H) (by omega)
  have hrhi : r < 13 := cancel_lt_right (by omega : 0 < H) (by omega)
  have hr : r = 1 ∨ r = 10 := by omega
  rcases hr with hr | hr
  · subst r
    have hs : s = 8 := by omega
    subst s
    omega
  · subst r
    exact ⟨rfl, by omega⟩

/-- Section 4: a two-digit head gives a unique carry parameter for each units digit. -/
theorem two_digit_head (H Q c rb s r : Int)
    (hH : 100 ≤ H) (hc0 : 0 < c) (hcH : c < H)
    (hs0 : 0 ≤ s) (hs9 : s ≤ 9)
    (hslo : s * H ≤ 10 * rb) (hshi : 10 * rb < (s + 1) * H)
    (hQ0 : 0 < Q) (hQH : Q < 10 * H)
    (hQ : Q = c - 1 - 100 * rb + r * H)
    (hr9 : r % 9 = 1) (hr10 : r % 10 = (-1 - s) % 10) :
    r = 19 + 9 * s := by
  have hrlo : 10 * s - 1 < r := by
    apply cancel_lt_right (by omega : 0 < H)
    simp only [Int.sub_mul, Int.mul_assoc, Int.one_mul]
    omega
  have hrhi : r < 10 * s + 20 := by
    apply cancel_lt_right (by omega : 0 < H)
    simp only [Int.add_mul, Int.mul_assoc, Int.one_mul] at hshi ⊢
    omega
  omega

/-- Section 5: the two bounds for the first trailing-zero branch are incompatible. -/
theorem eliminate_U (H U K T Q : Int)
    (hU : 10 ≤ U) (hQ0 : 0 < Q) (hT : U ≤ T) (hH : H = U * K)
    (hQ : 11 * K + 99 + U ≤ Q)
    (hupper : (T - 1) * Q ≤ 11 * (H - K) + 1 + 100 * (U - 1)) : False := by
  have hmul1 := Int.mul_le_mul_of_nonneg_right
    (show U - 1 ≤ T - 1 by omega) (show 0 ≤ Q by omega)
  have hmul2 := Int.mul_le_mul_of_nonneg_left hQ (show 0 ≤ U - 1 by omega)
  have hpos := Int.mul_pos (show 0 < U by omega) (show 0 < U - 2 by omega)
  rw [hH] at hupper
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_one, Int.one_mul, Int.mul_assoc] at hmul1 hmul2 hupper hpos
  have hcomm : U * (11 * K) = 11 * (U * K) := by
    rw [← Int.mul_assoc, Int.mul_comm U 11, Int.mul_assoc]
  rw [hcomm] at hmul2
  omega

/-- In the `U = 1` branch, a two-digit head fixes the small residue parameters. -/
theorem two_digit_U_one_parameters (H c b ell f s : Int)
    (hH : 100 ≤ H) (_hc0 : 0 < c) (hcH : c < H)
    (hb0 : 0 ≤ b) (hf0 : 1 ≤ f) (hf9 : f ≤ 9)
    (hell : ell = 10 - f ∨ ell = 11 - f)
    (hc10 : c % 10 = f) (hs : s = b % 10)
    (hblocks : 10 * H + b = ell * H + c - ell - 1) :
    ell = 10 ∧ f = 1 ∧ s = 0 := by
  have helo : 1 ≤ ell := by omega
  have hehi : ell ≤ 10 := by omega
  have h10 : 10 < ell + 1 := by
    apply cancel_lt_right (by omega : 0 < H)
    simp only [Int.add_mul, Int.one_mul]
    omega
  have he : ell = 10 := by omega
  have hf : f = 1 := by omega
  rw [he] at hblocks
  have hb : b = c - 11 := by omega
  exact ⟨he, hf, by omega⟩

/-- The exceptional narrow bound for a two-digit head contradicts carry parameter 19. -/
theorem two_digit_small_bound (H Q c rb r : Int)
    (hH : 0 < H) (hc : 0 < c) (hQH : Q < 2 * H)
    (hrb : 10 * rb < H) (hQ : Q = c - 1 - 100 * rb + r * H) :
    r < 12 := by
  apply cancel_lt_right hH
  omega

/-- Section 5: the one-digit head forces the central residue and exact block split. -/
theorem one_digit_U_one_parameters (H c a b ell f : Int)
    (hH : 100 ≤ H) (hH10 : H % 10 = 0) (hH9 : H % 9 = 1)
    (hc0 : 0 < c) (hcH : c < H) (hb0 : 0 ≤ b) (hbH : b < H)
    (hf0 : 1 ≤ f) (hf9 : f ≤ 9)
    (hell : ell = 10 - f ∨ ell = 11 - f)
    (hc10 : c % 10 = f) (hb10 : b % 10 = 9)
    (hC9 : (ell * H + c) % 9 = 2)
    (hblocks : a * H + b = ell * H + c - ell - 1) :
    f = 5 ∧ ell = 5 ∧ 5 < c ∧ a = 5 ∧ b = c - 6 := by
  have hmod := congrArg (fun x : Int => x % 10) hblocks
  simp only [Int.add_emod, Int.mul_emod, Int.sub_emod, hH10, hc10, hb10,
    Int.mul_zero, Int.zero_emod, Int.zero_add, Int.emod_emod] at hmod
  have he : f = 5 ∧ ell = 5 := by omega
  rcases he with ⟨hf, he⟩
  rw [he] at hC9 hblocks
  have hcr : (5 + c % 9) % 9 = 2 := by
    simpa only [Int.add_emod, Int.mul_emod, hH9, Int.emod_emod,
      (show (5 : Int) % 9 = 5 by decide), Int.mul_one] using hC9
  have hc : 5 < c := by omega
  have ha0 : 4 < a := by
    apply cancel_lt_right (by omega : 0 < H)
    omega
  have ha1 : a < 6 := by
    apply cancel_lt_right (by omega : 0 < H)
    omega
  have ha : a = 5 := by omega
  rw [ha] at hblocks
  exact ⟨hf, he, hc, ha, by omega⟩

/-- The `U > 1` block decomposition already forces the two-digit head. -/
theorem U_head_parameters (H U P a b ell : Int)
    (hH : 100 ≤ H) (hH10 : H % 10 = 0) (hP10 : P % 10 = 0)
    (hU : 10 ≤ U) (hP : P ≤ H - U) (hbH : b < H) (ha : a ≤ 10)
    (hell : ell = 0 ∨ ell = 1)
    (hblocks : a * H + b = 11 * H - P - ell - 1) :
    a = 10 ∧ b = H - P - ell - 1 ∧ b % 10 = 9 - ell := by
  have ha0 : 9 < a := by
    apply cancel_lt_right (by omega : 0 < H)
    omega
  have ha10 : a = 10 := by omega
  subst a
  have hb : b = H - P - ell - 1 := by omega
  refine ⟨rfl, hb, ?_⟩
  rw [hb]
  simp only [Int.sub_emod, hH10, hP10, Int.emod_emod]
  rcases hell with he | he <;> subst ell <;> decide

/-- The reversal identities in the `U > 1` branch supply its two scalar bounds. -/
theorem U_return_bounds (H U K P T Q rp rhc ell : Int)
    (hP : P ≤ 10 * K - U) (hrp : K ≤ 10 * rp)
    (hell : 0 ≤ ell) (hdiff : rhc - rp ≤ U - 1)
    (hQ : Q = 11 * K - P + 99 + 100 * rp)
    (hTQ : T * Q = 11 * H - P + 100 - 10 * ell + 100 * rhc) :
    11 * K + 99 + U ≤ Q ∧
      (T - 1) * Q ≤ 11 * (H - K) + 1 + 100 * (U - 1) := by
  constructor
  · omega
  · simp only [Int.sub_mul, Int.one_mul, Int.mul_sub]
    omega

/-- A positive power of ten is either ten or at least one hundred. -/
theorem ten_power_dichotomy (j : Nat) (hj : 0 < j) :
    (10 : Nat) ^ j = 10 ∨ 100 ≤ (10 : Nat) ^ j := by
  by_cases h : j = 1
  · left
    simp [h]
  · right
    have hp := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ j by omega)
    simpa using hp

/-- Section 5: the large second trailing-zero scale contradicts both possible return scales. -/
theorem eliminate_large_V (H V L T Q : Int)
    (_hH0 : 0 < H) (hL0 : 0 ≤ L) (hV : 100 ≤ V) (hHL : H = V * L)
    (hT : T = 10 ∨ 100 ≤ T)
    (hQlo : 9 * H < 10 * Q) (hQhi : 100 * Q < 111 * H)
    (hreturn : (T - 1) * Q = 11 * (H - L)) : False := by
  have hVL := Int.mul_le_mul_of_nonneg_right hV hL0
  rw [← hHL] at hVL
  rcases hT with hT | hT
  · rw [hT] at hreturn
    change 9 * Q = 11 * (H - L) at hreturn
    omega
  · have hQ0 : 0 ≤ Q := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right
      (show 99 ≤ T - 1 by omega) hQ0
    rw [hreturn] at hmul
    omega

/-- Once the second scale is ten, its return equation fixes both the exponent jump and quotient. -/
theorem V_ten_return (H L T Q : Int)
    (hH0 : 0 < H) (hHL : H = 10 * L) (hT : T = 10 ∨ 100 ≤ T)
    (hQlo : H < 10 * Q) (hreturn : (T - 1) * Q = 11 * (H - L)) :
    T = 10 ∧ Q = 11 * L := by
  have hT10 : T = 10 := by
    rcases hT with hT | hT
    · exact hT
    · have hmul := Int.mul_le_mul_of_nonneg_right
        (show 99 ≤ T - 1 by omega) (show 0 ≤ Q by omega)
      rw [hreturn] at hmul
      omega
  rw [hT10] at hreturn
  change 9 * Q = 11 * (H - L) at hreturn
  exact ⟨hT10, by omega⟩

/-- The reversal formula gives the narrow-scale lower bound without a separate estimate. -/
theorem V_ten_quotient_lower (H L Q x xp : Int)
    (hHL : H = 10 * L) (hx : 0 < x) (hxp : xp < L)
    (hQ : Q = 11 * L + 10 * x - 10 * xp) : H < 10 * Q := by
  omega

/-- The large-scale reversal estimates imply exactly the quotient interval used above. -/
theorem large_V_quotient_bounds (H V L Q x xp : Int)
    (hL : 0 < L) (hV : 100 ≤ V) (hHL : H = V * L)
    (hxp0 : 0 ≤ xp) (hxpL : xp < L)
    (hwordlo : 9 * H < 10 * (V * x)) (hwordhi : V * x < H)
    (hQ : Q = 11 * L + V * x - 10 * xp) :
    9 * H < 10 * Q ∧ 100 * Q < 111 * H := by
  have hVL := Int.mul_le_mul_of_nonneg_right hV (show 0 ≤ L by omega)
  rw [← hHL] at hVL
  constructor <;> omega

/-- Complete scalar scale classification, once the digit lemmas supply its stated bounds. -/
theorem return_scale_classification (H V L T Q : Int)
    (hH0 : 0 < H) (hL0 : 0 ≤ L) (hHL : H = V * L)
    (hV : V = 10 ∨ 100 ≤ V) (hT : T = 10 ∨ 100 ≤ T)
    (hlarge : 100 ≤ V → 9 * H < 10 * Q ∧ 100 * Q < 111 * H)
    (hten : V = 10 → H < 10 * Q)
    (hreturn : (T - 1) * Q = 11 * (H - L)) :
    V = 10 ∧ T = 10 ∧ Q = 11 * L := by
  have hV10 : V = 10 := by
    rcases hV with hV | hV
    · exact hV
    · obtain ⟨hlo, hhi⟩ := hlarge hV
      exact False.elim (eliminate_large_V H V L T Q hH0 hL0 hV hHL hT hlo hhi hreturn)
  have hHL10 : H = 10 * L := by simpa only [hV10] using hHL
  exact ⟨hV10, V_ten_return H L T Q hH0 hHL10 hT (hten hV10) hreturn⟩

/-- The classified quotient makes the remaining reversed inner block palindromic. -/
theorem inner_reverse_eq (L Q x xp : Int)
    (hQ : Q = 11 * L + 10 * x - 10 * xp) (hQfinal : Q = 11 * L) : x = xp := by
  omega

#print axioms one_digit_head
#print axioms two_digit_head
#print axioms eliminate_U
#print axioms two_digit_U_one_parameters
#print axioms two_digit_small_bound
#print axioms one_digit_U_one_parameters
#print axioms U_head_parameters
#print axioms U_return_bounds
#print axioms ten_power_dichotomy
#print axioms eliminate_large_V
#print axioms V_ten_return
#print axioms V_ten_quotient_lower
#print axioms large_V_quotient_bounds
#print axioms return_scale_classification
#print axioms inner_reverse_eq

end PaperX07Rigidity.Arithmetic

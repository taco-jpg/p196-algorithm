import P196.RenewalSourceObstructions.SourceRigidity.ThirdStep
import P196.RenewalSourceObstructions.SourceRigidity.UReversal
import P196.RenewalSourceObstructions.SourceRigidity.Canonical

/-! Elimination of positive trailing-zero valuation in an actual three-addition return. -/

namespace PaperX07Rigidity.UElimination

open X07GuardBridge ThirdStep

theorem scalar_return_equations (H K P ell c b rb rp rc rhc T Q : Int)
    (hCP : ell * H + c + P = 11 * K) (hb : b + P + ell + 1 = H)
    (hrb : 10 * rb + 10 * rp + 10 + ell * H = 10 * H)
    (hrc : rc + rhc + 1 = H)
    (hQ : Q = c - 1 - 100 * rb + (100 - 9 * ell) * H)
    (hTQ : T * Q = 110 * H + b + 1 - 100 - 100 * rc + (100 - 9 * ell)) :
    Q = 11 * K - P + 99 + 100 * rp ∧
      T * Q = 11 * H - P + 100 - 10 * ell + 100 * rhc := by
  simp only [Int.sub_mul, Int.mul_assoc] at hQ
  constructor <;> omega

/-- The paper's two return equations follow from actual padded reversals of the blocks. -/
theorem actual_return_equations (h z P C ell c b T Q : Nat) (r : Int)
    (hh : 0 < h) (hP : P < 10 ^ h) (hP10 : P % 10 = 0)
    (hell : ell = 0 ∨ ell = 1) (hc0 : 0 < c) (hc : c < 10 ^ h)
    (hC : C = ell * 10 ^ h + c) (hCP : C + P = 11 * 10 ^ (h - z))
    (hb : b + P + ell + 1 = 10 ^ h) (hr : r = 100 - 9 * (ell : Int))
    (hQ : (Q : Int) = G h 10 b c + r * (10 ^ h : Nat))
    (hTQ : (T : Int) * Q = J h 10 b c + r) :
    (Q : Int) = 11 * (10 ^ (h - z) : Nat) - P + 99 + 100 * paddedReverse h P ∧
      (T : Int) * Q = 11 * (10 ^ h : Nat) - P + 100 - 10 * (ell : Int) +
        100 * paddedReverse h (10 ^ h - c) := by
  have hRb := U_reversal_b h P b ell hh hP hP10 hell hb
  have hRc := reverse_complement h (c - 1) (by omega)
  rw [show 10 ^ h - 1 - (c - 1) = 10 ^ h - c by omega] at hRc
  have hcp : (ell : Int) * (10 ^ h : Nat) + c + P = 11 * (10 ^ (h - z) : Nat) := by
    have he : ell * 10 ^ h + c + P = 11 * 10 ^ (h - z) := by omega
    exact congrArg Int.ofNat he
  have hbI : (b : Int) + P + ell + 1 = (10 ^ h : Nat) := congrArg Int.ofNat hb
  have hrbI : 10 * (paddedReverse h b : Int) + 10 * paddedReverse h P + 10 +
      (ell : Int) * (10 ^ h : Nat) = 10 * (10 ^ h : Nat) := congrArg Int.ofNat hRb
  have hrcI : (paddedReverse h (c - 1) : Int) + paddedReverse h (10 ^ h - c) + 1 =
      (10 ^ h : Nat) := by
    have he : paddedReverse h (c - 1) + paddedReverse h (10 ^ h - c) + 1 = 10 ^ h := by omega
    exact congrArg Int.ofNat he
  change (Q : Int) = (c : Int) - 1 - 100 * paddedReverse h b + r * (10 ^ h : Nat) at hQ
  change (T : Int) * Q = 110 * (10 ^ h : Nat) + b + 1 - 100 -
    100 * paddedReverse h (c - 1) + r at hTQ
  rw [hr] at hQ hTQ
  exact scalar_return_equations (10 ^ h : Nat) (10 ^ (h - z) : Nat) P ell c b
    (paddedReverse h b) (paddedReverse h P) (paddedReverse h (c - 1))
    (paddedReverse h (10 ^ h - c)) T Q hcp hbI hrbI hrcI hQ hTQ

/-- Exact valuation of `P` puts a nonzero leading digit into its padded reversal. -/
theorem P_reversal_lower (h z P p : Nat) (hz : z < h)
    (hP : P = 10 ^ z * p) (hp10 : p % 10 ≠ 0) (hPH : P < 10 ^ h) :
    10 ^ (h - z) ≤ 10 * paddedReverse h P := by
  have hsplit := ten_power_split h z (by omega)
  have hpK : p < 10 ^ (h - z) := by
    apply (Nat.mul_lt_mul_left (Nat.pow_pos (by decide : 0 < 10) (n := z))).mp
    rw [← hP, ← hsplit]
    exact hPH
  have hr := reverse_low_zeros z (h - z) p hpK
  rw [show z + (h - z) = h by omega, ← hP] at hr
  obtain ⟨hlo, _⟩ := reverse_leading_scaled (h - z) p (by omega)
  have hs := Nat.mul_le_mul_right (10 ^ (h - z)) (show 1 ≤ p % 10 by omega)
  simp only [Nat.one_mul] at hs
  rw [← hr] at hlo
  omega

theorem quotient_units (h z P Q : Nat) (hz : z < h) (hP10 : P % 10 = 0)
    (hQ : (Q : Int) = 11 * (10 ^ (h - z) : Nat) - P + 99 + 100 * paddedReverse h P) :
    Q % 10 = 9 := by
  have hK10 := ten_power_units (h - z) (by omega)
  have hbalance : Q + P = 11 * 10 ^ (h - z) + 99 + 100 * paddedReverse h P := by omega
  omega

/-- Divisibility comes from the high nines in the actual reversed block. -/
theorem return_product_divisible (h z j P ell c Q : Nat)
    (hw : 2 * z + 2 ≤ h) (hc0 : 0 < c) (hcH : c < 10 ^ h)
    (hcSmall : c < 100 * 10 ^ (h - z))
    (hell : ell = 0 ∨ ell = 1) (hellz : ell = 1 → z = 1)
    (hPdiv : 10 ^ z ∣ P)
    (hTQ : ((10 ^ j : Nat) : Int) * Q = 11 * (10 ^ h : Nat) - P + 100 -
      10 * (ell : Int) + 100 * paddedReverse h (10 ^ h - c)) :
    10 ^ z ∣ 10 ^ j * Q := by
  have hRd := U_reversal_divisibility h z c hw hc0 hcH hcSmall
  have hHd : 10 ^ z ∣ 11 * 10 ^ h := by
    refine ⟨11 * 10 ^ (h - z), ?_⟩
    rw [ten_power_split h z (by omega)]
    ac_rfl
  have hEd : 10 ^ z ∣ 10 * ell := by
    rcases hell with he | he
    · rw [he, Nat.mul_zero]
      exact Nat.dvd_zero _
    · rw [hellz he, he]
      decide
  have hbalance : 10 ^ j * Q + (P + 10 * ell) =
      11 * 10 ^ h + 100 * (1 + paddedReverse h (10 ^ h - c)) := by
    have ht : ((10 ^ j * Q : Nat) : Int) = ((10 ^ j : Nat) : Int) * Q := by
      rw [Int.ofNat_mul]
    omega
  have hd := Nat.dvd_sub (Nat.dvd_add hHd hRd) (Nat.dvd_add hPdiv hEd)
  have he : 11 * 10 ^ h + 100 * (1 + paddedReverse h (10 ^ h - c)) -
      (P + 10 * ell) = 10 ^ j * Q := by omega
  rwa [he] at hd

/-- An actual guarded three-addition return has no trailing zeros in its mirror difference. -/
theorem valuation_zero (h q j Q : Nat) (e : CanonicalExit h q)
    (hj : 0 < j) (hQ0 : 0 < Q) (hguard : Q < 10 ^ h * 10 ^ j) (hQ9 : Q % 9 = 2)
    (hreturn : Lychrel196.step (blockNumber h e.a e.b e.c) = (10 ^ h * 10 ^ j - 1) * Q) :
    e.z = 0 := by
  by_cases hz0 : e.z = 0
  · exact hz0
  · have hz : 0 < e.z := by omega
    have hw := e.width
    have hh : 0 < h := by omega
    have hH100 : 100 ≤ 10 ^ h := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ h by omega)
    have hU0 : 0 < 10 ^ e.z := Nat.pow_pos (by decide)
    have hU10 : 10 ≤ 10 ^ e.z := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ e.z by omega)
    have hsplit := ten_power_split h e.z (by omega)
    have h10K : 10 * 10 ^ (h - e.z) ≤ 10 ^ h := by
      have hs := Nat.mul_le_mul_right (10 ^ (h - e.z)) hU10
      rwa [← hsplit] at hs
    have hPdiv : 10 ^ e.z ∣ e.P := ⟨e.p, e.P_factor⟩
    have hKdiv : 10 ^ e.z ∣ 10 * 10 ^ (h - e.z) := by
      refine ⟨10 * 10 ^ (h - 2 * e.z), ?_⟩
      have he : 10 ^ (h - e.z) = 10 ^ e.z * 10 ^ (h - 2 * e.z) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [he]
      ac_rfl
    have hgap := multiple_gap (10 ^ e.z) e.P (10 * 10 ^ (h - e.z))
      hU0 hPdiv hKdiv e.P_bound
    have hPH : e.P < 10 ^ h := by omega
    have hP10 : e.P % 10 = 0 := by
      rw [e.P_factor, Nat.mul_mod, ten_power_units e.z hz, Nat.zero_mul, Nat.zero_mod]
    obtain ⟨hell, hellz⟩ := U_ell_bounds h e.z e.C e.ell e.c hw hz e.C_bound e.C_split
    have htop := e.top_balance
    have htopI : (e.a : Int) * (10 ^ h : Nat) + e.b + e.P + e.ell + 1 =
        11 * (10 ^ h : Nat) := congrArg Int.ofNat htop
    have hH10 := ten_power_units h hh
    have hhead := Arithmetic.U_head_parameters (10 ^ h : Nat) (10 ^ e.z : Nat)
      e.P e.a e.b e.ell (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := e.middle_bound; omega) (by have := e.head_bound; omega)
      (by omega) (by omega)
    have ha10 : e.a = 10 := by omega
    have hb : e.b + e.P + e.ell + 1 = 10 ^ h := by
      rw [ha10] at htop
      omega
    have hZ9 : blockNumber h 10 e.b e.c % 9 = 0 := by
      simpa only [ha10] using e.second_mod9
    have hreturn10 : Lychrel196.step (blockNumber h 10 e.b e.c) =
        (10 ^ h * 10 ^ j - 1) * Q := by simpa only [ha10] using hreturn
    obtain ⟨r, hQr, hTQr, hr9, hr10⟩ := actual_return_parameters h 10 e.b e.c (10 ^ j) Q
      hh (by decide) (by decide) e.middle_bound e.low_pos e.low_bound
      (Nat.pow_pos (by decide)) (ten_power_units j hj) hQ9 hZ9 hreturn10
    have hQbound := two_digit_quotient_bound h e.b e.c (10 ^ j) Q (by omega)
      e.middle_bound e.low_pos e.low_bound (Arithmetic.ten_power_dichotomy j hj) hguard hreturn10
    obtain ⟨hrlo, hrhi⟩ := reverse_leading_scaled h e.b hh
    have hrloI : ((e.b % 10 : Nat) : Int) * (10 ^ h : Nat) ≤
        10 * (paddedReverse h e.b : Int) := Int.ofNat_le.mpr hrlo
    have hrhiI : 10 * (paddedReverse h e.b : Int) <
        (((e.b % 10 : Nat) : Int) + 1) * (10 ^ h : Nat) := Int.ofNat_lt.mpr hrhi
    have hQrScalar : (Q : Int) = (e.c : Int) - 1 - 100 * paddedReverse h e.b +
        r * (10 ^ h : Nat) := hQr
    have hrform := Arithmetic.two_digit_head (10 ^ h : Nat) Q e.c (paddedReverse h e.b)
      (e.b % 10 : Nat) r (by omega) (by have := e.low_pos; omega)
      (by have := e.low_bound; omega) (by omega) (by omega) hrloI hrhiI
      (by omega) hQbound hQrScalar hr9 (by omega)
    have hs : ((e.b % 10 : Nat) : Int) = 9 - (e.ell : Int) := by omega
    rw [hs] at hrform
    have hr : r = 100 - 9 * (e.ell : Int) := by omega
    obtain ⟨hQeq, hTQeq⟩ := actual_return_equations h e.z e.P e.C e.ell e.c e.b (10 ^ j) Q r
      hh hPH hP10 hell e.low_pos e.low_bound e.C_split e.C_balance hb hr hQr hTQr
    have hQ10 := quotient_units h e.z e.P Q (by omega) hP10 hQeq
    have hcSmall : e.c < 100 * 10 ^ (h - e.z) := by
      have hC := e.C_bound
      have hCs := e.C_split
      omega
    have hdiv := return_product_divisible h e.z j e.P e.ell e.c Q hw e.low_pos e.low_bound
      hcSmall hell hellz hPdiv hTQeq
    have hzj := exact_power_divisor_exponent e.z j Q (by omega) hdiv
    have hTU := Nat.pow_le_pow_right (by decide : 0 < 10) hzj
    have hRp := P_reversal_lower h e.z e.P e.p (by omega) e.P_factor e.P_unit_digit hPH
    obtain ⟨hnear, _⟩ := U_reversal_near h e.z e.P e.C e.ell e.c hw hPH e.low_pos
      e.low_bound e.C_split e.C_balance
    have hbounds := Arithmetic.U_return_bounds (10 ^ h : Nat) (10 ^ e.z : Nat)
      (10 ^ (h - e.z) : Nat) e.P (10 ^ j : Nat) Q (paddedReverse h e.P)
      (paddedReverse h (10 ^ h - e.c)) e.ell (by omega) (by omega) (by omega)
      (by omega) hQeq hTQeq
    have hsplitI : ((10 ^ h : Nat) : Int) =
        ((10 ^ e.z : Nat) : Int) * (10 ^ (h - e.z) : Nat) := congrArg Int.ofNat hsplit
    exact False.elim (Arithmetic.eliminate_U (10 ^ h : Nat) (10 ^ e.z : Nat)
      (10 ^ (h - e.z) : Nat) (10 ^ j : Nat) Q (by omega) (by omega) (by omega)
      hsplitI hbounds.1 hbounds.2)

/-- The same conclusion stated directly for three ordinary additions of the source integer. -/
theorem valuation_zero_of_source_return (h q j Q : Nat) (e : CanonicalExit h q)
    (hj : 0 < j) (hQ0 : 0 < Q) (hguard : Q < 10 ^ h * 10 ^ j) (hQ9 : Q % 9 = 2)
    (hreturn : Lychrel196.step (Lychrel196.step (Lychrel196.step ((10 ^ h - 1) * q))) =
      (10 ^ h * 10 ^ j - 1) * Q) : e.z = 0 := by
  rw [e.second_step] at hreturn
  exact valuation_zero h q j Q e hj hQ0 hguard hQ9 hreturn

#print axioms actual_return_equations
#print axioms return_product_divisible
#print axioms valuation_zero
#print axioms valuation_zero_of_source_return

end PaperX07Rigidity.UElimination

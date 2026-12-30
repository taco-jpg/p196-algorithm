import P196.RenewalSourceObstructions.SourceRigidity.Canonical
import P196.RenewalSourceObstructions.SourceRigidity.VReversal

/-! The actual zero-scale branch forces the leading block and residue to be five. -/

namespace PaperX07Rigidity

open X07GuardBridge Lychrel196

theorem zero_scale_digits {h q : Nat} (e : CanonicalExit h q) (hz : e.z = 0) :
    let f := e.δ % 10
    1 ≤ f ∧ f ≤ 9 ∧ (e.ell = 10 - f ∨ e.ell = 11 - f) ∧
      e.c % 10 = f ∧
      e.a * 10 ^ h + e.b + e.ell + 1 = e.ell * 10 ^ h + e.c := by
  have hw := e.width
  have hc0 := e.low_pos
  have hcH := e.low_bound
  have hδ0 := e.delta_pos
  have hδH := e.delta_bound
  rw [hz, Nat.sub_zero] at hδH
  have hδu := e.delta_factor
  rw [hz, Nat.pow_zero, Nat.one_mul] at hδu
  have hu := e.unit_digit
  have hf0 : 1 ≤ e.δ % 10 := by omega
  have hf9 : e.δ % 10 ≤ 9 := by omega
  have hCP := e.C_balance
  rw [hz, Nat.sub_zero] at hCP
  have hP := e.P_balance
  have hC : e.C + 10 * paddedReverse h e.δ = 11 * 10 ^ h + e.δ := by omega
  have hsplit := e.C_split
  have hlohi := reverse_leading_scaled h e.δ (by omega)
  have hdlo := hlohi.1
  have hdhi := hlohi.2
  simp only [Nat.add_mul, Nat.one_mul] at hdhi
  rw [hsplit] at hC
  have hsumlo : 10 ≤ e.ell + e.δ % 10 := by
    by_cases he : 10 ≤ e.ell + e.δ % 10
    · exact he
    · have hm := Nat.mul_le_mul_right (10 ^ h) (show e.ell + e.δ % 10 + 2 ≤ 11 by omega)
      simp only [Nat.add_mul] at hm
      omega
  have hsumhi : e.ell + e.δ % 10 ≤ 11 := by
    by_cases he : e.ell + e.δ % 10 ≤ 11
    · exact he
    · have hm := Nat.mul_le_mul_right (10 ^ h) (show 12 ≤ e.ell + e.δ % 10 by omega)
      simp only [Nat.add_mul] at hm
      omega
  have hell : e.ell = 10 - e.δ % 10 ∨ e.ell = 11 - e.δ % 10 := by omega
  have hH10 := ten_power_units h (by omega)
  have hC10 : e.C % 10 = e.δ % 10 := by
    have hc := e.C_balance
    rw [hz, Nat.sub_zero] at hc
    omega
  have hc10 : e.c % 10 = e.δ % 10 := by
    rw [e.C_split, Nat.add_mod, Nat.mul_mod, hH10, Nat.mul_zero,
      Nat.zero_mod, Nat.zero_add, Nat.mod_mod] at hC10
    exact hC10
  have hab := e.top_balance
  have ht : e.a * 10 ^ h + e.b + e.ell + 1 = e.ell * 10 ^ h + e.c := by omega
  exact ⟨hf0, hf9, hell, hc10, ht⟩

/-- Section 5's head classification is obtained from a genuine third ordinary addition. -/
theorem zero_scale_head {h q : Nat} (e : CanonicalExit h q) (hz : e.z = 0)
    (j Q : Nat) (hj : 0 < j) (hQ0 : 0 < Q) (hQguard : Q < 10 ^ h * 10 ^ j)
    (hQ9 : Q % 9 = 2)
    (hreturn : step (ThirdStep.blockNumber h e.a e.b e.c) = (10 ^ h * 10 ^ j - 1) * Q) :
    e.δ % 10 = 5 ∧ e.ell = 5 ∧ 5 < e.c ∧ e.a = 5 ∧ e.b + 6 = e.c ∧
      (Q : Int) = (e.c : Int) - 5 - 10 * (paddedReverse h e.b : Int) + 10 * (10 ^ h : Nat) ∧
      (10 ^ j : Nat) * (Q : Int) =
        15 * (10 ^ h : Nat) + (e.c : Int) - 5 - 10 * (paddedReverse h (e.c - 1) : Int) := by
  have hw := e.width
  have hh : 2 ≤ h := by omega
  have hH100 : 100 ≤ 10 ^ h := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 10) hh
  have hH10 := ten_power_units h (by omega)
  have hH9 := ten_pow_mod9 h
  have hT := Arithmetic.ten_power_dichotomy j hj
  have hT10 : 10 ≤ 10 ^ j := by rcases hT with ht | ht <;> omega
  have hTp : 0 < 10 ^ j := Nat.pow_pos (by omega)
  have hTm := ten_power_units j hj
  obtain ⟨hf0, hf9, hell, hc10, htop⟩ := zero_scale_digits e hz
  have hellI : (e.ell : Int) = 10 - (e.δ % 10 : Int) ∨
      (e.ell : Int) = 11 - (e.δ % 10 : Int) := by rcases hell with he | he <;> omega
  have htopI := congrArg (fun x : Nat => (x : Int)) htop
  simp only [Int.natCast_add, Int.natCast_mul] at htopI
  have hCI := congrArg (fun x : Nat => (x : Int)) e.C_split
  simp only [Int.natCast_add, Int.natCast_mul] at hCI
  have hC9 := e.C_mod9
  have hC9I : ((e.ell : Int) * (10 ^ h : Nat) + (e.c : Int)) % 9 = 2 := by omega
  obtain ⟨r, hQr, hTQr, hr9, hr10⟩ := ThirdStep.actual_return_parameters h e.a e.b e.c
    (10 ^ j) Q (by omega) e.head_pos e.head_bound e.middle_bound e.low_pos e.low_bound
    hTp hTm hQ9 e.second_mod9 hreturn
  obtain ⟨hslo, hshi⟩ := reverse_leading_scaled h e.b (by omega)
  have hsloI : (e.b % 10 : Int) * (10 ^ h : Nat) ≤ 10 * (paddedReverse h e.b : Int) := by
    have hi : ((e.b % 10 * 10 ^ h : Nat) : Int) ≤ ((10 * paddedReverse h e.b : Nat) : Int) := by omega
    simpa only [Int.natCast_mul] using hi
  have hshiI : 10 * (paddedReverse h e.b : Int) < ((e.b % 10 : Int) + 1) * (10 ^ h : Nat) := by
    have hi : ((10 * paddedReverse h e.b : Nat) : Int) < (((e.b % 10 + 1) * 10 ^ h : Nat) : Int) := by omega
    simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] using hi
  have ha : e.a < 10 := by
    by_cases ha : e.a < 10
    · exact ha
    · have ha10 : e.a = 10 := by have := e.head_bound; omega
      have hblocks : 10 * (10 ^ h : Nat) + (e.b : Int) =
          (e.ell : Int) * (10 ^ h : Nat) + (e.c : Int) - (e.ell : Int) - 1 := by
        rw [ha10] at htopI
        change 10 * (10 ^ h : Nat) + (e.b : Int) + (e.ell : Int) + 1 = _ at htopI
        omega
      obtain ⟨he10, hf1, hs0⟩ := Arithmetic.two_digit_U_one_parameters
        (10 ^ h : Nat) e.c e.b e.ell (e.δ % 10) (e.b % 10)
        (by omega) (by have := e.low_pos; omega) (by have := e.low_bound; omega)
        (by omega) (by omega) (by omega) hellI (by omega) (by omega) hblocks
      have hc1 : e.c % 10 = 1 := by omega
      have hreturn10 : step (ThirdStep.blockNumber h 10 e.b e.c) =
          (10 ^ h * 10 ^ j - 1) * Q := by simpa only [ha10] using hreturn
      have hQten := ThirdStep.two_digit_quotient_bound h e.b e.c (10 ^ j) Q hh
        e.middle_bound e.low_pos e.low_bound hT hQguard hreturn10
      have hQtwo := ThirdStep.two_digit_unit_one_quotient_bound h e.b e.c (10 ^ j) Q hh
        e.middle_bound e.low_pos e.low_bound hc1 hT hQguard hreturn10
      have hQscalar : (Q : Int) = (e.c : Int) - 1 - 100 * (paddedReverse h e.b : Int) +
          r * (10 ^ h : Nat) := by simpa [ThirdStep.G, ThirdStep.headScale, ThirdStep.headReverse, ha10] using hQr
      have hcarry := Arithmetic.two_digit_head (10 ^ h : Nat) Q e.c
        (paddedReverse h e.b) (e.b % 10) r (by omega)
        (by have := e.low_pos; omega) (by have := e.low_bound; omega)
        (by omega) (by omega) hsloI hshiI (by omega) hQten hQscalar hr9 (by omega)
      have hs0N : e.b % 10 = 0 := by omega
      have hsmall : 10 * paddedReverse h e.b < 10 ^ h := by
        have hs' := hshi
        rw [hs0N] at hs'
        simpa using hs'
      have hn := Arithmetic.two_digit_small_bound (10 ^ h : Nat) Q e.c
        (paddedReverse h e.b) r (by omega) (by have := e.low_pos; omega) hQtwo
        (by omega) hQscalar
      omega
  have hQthree := ThirdStep.one_digit_quotient_bound h e.a e.b e.c (10 ^ j) Q hh
    e.head_pos ha e.middle_bound e.low_pos e.low_bound hT10 hreturn
  have hQscalar : (Q : Int) = (e.c : Int) - (e.a : Int) -
      10 * (paddedReverse h e.b : Int) + r * (10 ^ h : Nat) := by
    simpa [ThirdStep.G, ThirdStep.headScale, ThirdStep.headReverse, ha] using hQr
  have hrb := paddedReverse_lt h e.b
  obtain ⟨hr, hs⟩ := Arithmetic.one_digit_head (10 ^ h : Nat) Q e.c e.a
    (paddedReverse h e.b) (e.b % 10) r (by omega)
    (by have := e.low_pos; omega) (by have := e.low_bound; omega)
    (by have := e.head_pos; omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hsloI (by omega) hQthree hQscalar hr9 (by omega)
  have hblocks : (e.a : Int) * (10 ^ h : Nat) + (e.b : Int) =
      (e.ell : Int) * (10 ^ h : Nat) + (e.c : Int) - (e.ell : Int) - 1 := by omega
  obtain ⟨hf5, he5, hc5, ha5, hb⟩ := Arithmetic.one_digit_U_one_parameters
    (10 ^ h : Nat) e.c e.a e.b e.ell (e.δ % 10)
    (by omega) (by omega) (by omega) (by have := e.low_pos; omega)
    (by have := e.low_bound; omega) (by omega) (by have := e.middle_bound; omega)
    (by omega) (by omega) hellI (by omega) (by omega) hC9I hblocks
  have ha5N : e.a = 5 := by omega
  have hQfinal : (Q : Int) = (e.c : Int) - 5 - 10 * (paddedReverse h e.b : Int) +
      10 * (10 ^ h : Nat) := by rw [hr, ha5N] at hQscalar; exact hQscalar
  have hTQfinal : (10 ^ j : Nat) * (Q : Int) =
      15 * (10 ^ h : Nat) + (e.c : Int) - 5 - 10 * (paddedReverse h (e.c - 1) : Int) := by
    rw [hr, ha5N] at hTQr
    simp [ThirdStep.J, ThirdStep.headScale] at hTQr
    omega
  exact ⟨by omega, by omega, by omega, ha5N, by omega, hQfinal, hTQfinal⟩

end PaperX07Rigidity

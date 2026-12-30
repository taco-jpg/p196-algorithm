import P196.RenewalSourceObstructions.SourceRigidity.Head

/-! The second exact trailing-zero scale fixes the return exponent and quotient. -/

namespace PaperX07Rigidity

open X07GuardBridge Lychrel196

theorem head_five_width {h q : Nat} (e : CanonicalExit h q) (hz : e.z = 0)
    (hf : e.δ % 10 = 5) (hell : e.ell = 5) : 3 ≤ h := by
  have hw := e.width
  by_cases hh : 3 ≤ h
  · exact hh
  · have h2 : h = 2 := by omega
    subst h
    have hδ := e.delta_bound
    rw [hz, Nat.sub_zero] at hδ
    change e.δ < 100 at hδ
    have hδ9 := e.delta_mod9
    have hδ45 : e.δ = 45 := by omega
    have hp := e.P_balance
    rw [hδ45] at hp
    have hr : paddedReverse 2 45 = 54 := by decide
    rw [hr] at hp
    have hc := e.C_balance
    rw [hz, Nat.sub_zero] at hc
    change e.C + e.P = 1100 at hc
    have hsplit := e.C_split
    rw [hell] at hsplit
    change e.C = 500 + e.c at hsplit
    have hcb := e.low_bound
    change e.c < 100 at hcb
    omega

private theorem scale_equations (H L V x xp c rb rc T Q : Int)
    (hc : c - 5 = V * x)
    (hrb : 10 * rb + 11 * L = 10 * xp + 10 * H)
    (hrc : 10 * rc = 4 * H + 10 * xp)
    (hQ : Q = c - 5 - 10 * rb + 10 * H)
    (hTQ : T * Q = 15 * H + c - 5 - 10 * rc) :
    Q = 11 * L + V * x - 10 * xp ∧ (T - 1) * Q = 11 * (H - L) := by
  simp only [Int.sub_mul, Int.one_mul, Int.mul_sub]
  constructor <;> omega

private theorem power_ten_eq_one (v : Nat) (hv : 0 < v) (he : 10 ^ v = 10) : v = 1 := by
  by_cases hv1 : v = 1
  · exact hv1
  · have hp := Nat.pow_le_pow_right (by omega : 0 < 10) (show 2 ≤ v by omega)
    change 100 ≤ 10 ^ v at hp
    omega

set_option maxHeartbeats 2000000 in
/-- The genuine zero-scale third-step return has exactly the exponent increment and quotient claimed. -/
theorem zero_scale_return_data {h q : Nat} (e : CanonicalExit h q) (hz : e.z = 0)
    (j Q : Nat) (hj : 0 < j) (hQ0 : 0 < Q) (hQguard : Q < 10 ^ h * 10 ^ j)
    (hQ9 : Q % 9 = 2)
    (hreturn : step (ThirdStep.blockNumber h e.a e.b e.c) = (10 ^ h * 10 ^ j - 1) * Q) :
    3 ≤ h ∧ j = 1 ∧ Q = 11 * 10 ^ (h - 1) ∧
      ∃ x, 0 < x ∧ 10 ^ (h - 2) ≤ x ∧ x < 10 ^ (h - 1) ∧
        e.c = 10 * x + 5 ∧ Palindrome x := by
  obtain ⟨hf, hell, hc5, ha5, hb, hQ, hTQ⟩ :=
    zero_scale_head e hz j Q hj hQ0 hQguard hQ9 hreturn
  have hh3 := head_five_width e hz hf hell
  have hcH := e.low_bound
  have hc10 : e.c % 10 = 5 := by
    have hs := (zero_scale_digits e hz).2.2.2.1
    omega
  obtain ⟨v, x, hx0, hx10, hcx⟩ := decimal_valuation (e.c - 5) (by omega)
  have hv0 : 0 < v := by
    by_cases hv : v = 0
    · rw [hv, Nat.pow_zero, Nat.one_mul] at hcx
      omega
    · omega
  have hV0 : 0 < 10 ^ v := Nat.pow_pos (by omega)
  have hVsmall : 10 ^ v < 10 ^ h := by
    have hm := Nat.mul_le_mul_left (10 ^ v) hx0
    simp only [Nat.mul_one] at hm
    omega
  have hvh : v < h := (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp hVsmall
  have hHL := ten_power_split h v (by omega)
  have hx : x < 10 ^ (h - v) := by
    apply (Nat.mul_lt_mul_left hV0).mp
    rw [← hHL, ← hcx]
    omega
  have hc : e.c = 10 ^ v * x + 5 := by omega
  obtain ⟨hrb, hrc⟩ := V_reversal_blocks h v x e.c e.b hv0 hvh hx0 hx10 hx hc hb
  let xp := paddedReverse (h - v) x
  have hxp : xp < 10 ^ (h - v) := paddedReverse_lt (h - v) x
  have hL0 : 0 < 10 ^ (h - v) := Nat.pow_pos (by omega)
  have hH0 : 0 < 10 ^ h := Nat.pow_pos (by omega)
  have hHLi := congrArg (fun x : Nat => (x : Int)) hHL
  simp only [Int.natCast_mul] at hHLi
  have hcI := congrArg (fun x : Nat => (x : Int)) hc
  have hrbI := congrArg (fun x : Nat => (x : Int)) hrb
  have hrcI := congrArg (fun x : Nat => (x : Int)) hrc
  simp only [Int.natCast_add, Int.natCast_mul] at hcI hrbI hrcI
  have hcI' : (e.c : Int) - 5 = (10 ^ v : Nat) * (x : Int) := by omega
  have hrbI' : 10 * (paddedReverse h e.b : Int) + 11 * (10 ^ (h - v) : Nat) =
      10 * (xp : Int) + 10 * (10 ^ h : Nat) := hrbI
  have hrcI' : 10 * (paddedReverse h (e.c - 1) : Int) =
      4 * (10 ^ h : Nat) + 10 * (xp : Int) := hrcI
  obtain ⟨hQformula, hreturnEq⟩ := scale_equations (10 ^ h : Nat) (10 ^ (h - v) : Nat)
    (10 ^ v : Nat) x xp e.c (paddedReverse h e.b) (paddedReverse h (e.c - 1))
    (10 ^ j : Nat) Q hcI' hrbI' hrcI' hQ hTQ
  have hV := Arithmetic.ten_power_dichotomy v hv0
  have hT := Arithmetic.ten_power_dichotomy j hj
  have hVI : ((10 ^ v : Nat) : Int) = 10 ∨ 100 ≤ ((10 ^ v : Nat) : Int) := by
    rcases hV with he | he <;> omega
  have hTI : ((10 ^ j : Nat) : Int) = 10 ∨ 100 ≤ ((10 ^ j : Nat) : Int) := by
    rcases hT with he | he <;> omega
  have hlarge : 100 ≤ ((10 ^ v : Nat) : Int) →
      9 * (10 ^ h : Nat) < 10 * (Q : Int) ∧ 100 * (Q : Int) < 111 * (10 ^ h : Nat) := by
    intro hV100
    have hv2 : 2 ≤ v := by
      by_cases hle : 2 ≤ v
      · exact hle
      · have hv1 : v = 1 := by omega
        rw [hv1] at hV100
        contradiction
    have hδH := e.delta_bound
    rw [hz, Nat.sub_zero] at hδH
    have hy : e.δ / 10 < 10 ^ (h - 1) := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 10)).mpr
      have hp := ten_power_split h 1 (by omega)
      rw [hp] at hδH
      simpa only [Nat.pow_one, Nat.mul_comm] using hδH
    have hCP := e.C_balance
    rw [hz, Nat.sub_zero, e.C_split, hell] at hCP
    have hinner := V_inner_difference h e.δ (paddedReverse h e.δ) e.P e.c
      (by omega) hf rfl e.P_balance hCP
    rw [hcx] at hinner
    have hword := V_large_word_lower h v x (e.δ / 10) (by omega) hv2 hy hinner
    have hwordI : 9 * (10 ^ h : Nat) < 10 * ((10 ^ v : Nat) * (x : Int)) := by
      have hs : ((9 * 10 ^ h : Nat) : Int) < ((10 * (10 ^ v * x) : Nat) : Int) := by omega
      simpa only [Int.natCast_mul] using hs
    have hwordHi : (10 ^ v : Nat) * (x : Int) < (10 ^ h : Nat) := by
      have hs : ((10 ^ v * x : Nat) : Int) < ((10 ^ h : Nat) : Int) := by omega
      simpa only [Int.natCast_mul] using hs
    exact Arithmetic.large_V_quotient_bounds (10 ^ h : Nat) (10 ^ v : Nat)
      (10 ^ (h - v) : Nat) Q x xp (by omega) hV100 hHLi (by omega) (by omega)
      hwordI hwordHi hQformula
  have hten : ((10 ^ v : Nat) : Int) = 10 → (10 ^ h : Nat) < 10 * (Q : Int) := by
    intro hv10
    have hh : ((10 ^ h : Nat) : Int) = 10 * (10 ^ (h - v) : Nat) := by
      rw [hv10] at hHLi
      exact hHLi
    have hQ' : (Q : Int) = 11 * (10 ^ (h - v) : Nat) + 10 * (x : Int) - 10 * (xp : Int) := by
      rwa [hv10] at hQformula
    exact Arithmetic.V_ten_quotient_lower (10 ^ h : Nat) (10 ^ (h - v) : Nat)
      Q x xp hh (by omega) (by omega) hQ'
  obtain ⟨hV10, hT10, hQfinal⟩ := Arithmetic.return_scale_classification
    (10 ^ h : Nat) (10 ^ v : Nat) (10 ^ (h - v) : Nat) (10 ^ j : Nat) Q
    (by omega) (by omega) hHLi hVI hTI hlarge hten hreturnEq
  have hv1 := power_ten_eq_one v hv0 (by omega)
  have hj1 := power_ten_eq_one j hj (by omega)
  rw [hv1] at hQfinal
  have hQNat : Q = 11 * 10 ^ (h - 1) := by omega
  dsimp [xp] at hQformula
  rw [hv1] at hQformula hx hc
  change (Q : Int) = 11 * (10 ^ (h - 1) : Nat) + 10 * (x : Int) -
    10 * (paddedReverse (h - 1) x : Int) at hQformula
  have hpalI := Arithmetic.inner_reverse_eq (10 ^ (h - 1) : Nat) Q x
    (paddedReverse (h - 1) x) hQformula hQfinal
  have hpal : paddedReverse (h - 1) x = x := by omega
  have hlead := (reverse_leading_bounds (h - 2) x).1
  rw [show h - 2 + 1 = h - 1 by omega, hpal] at hlead
  have hmul := Nat.mul_le_mul_right (10 ^ (h - 2)) (show 1 ≤ x % 10 by omega)
  simp only [Nat.one_mul] at hmul
  have hxlo : 10 ^ (h - 2) ≤ x := by omega
  have hp := reverse_canonical (h - 1) x (by omega)
    (by simpa only [show h - 1 - 1 = h - 2 by omega] using hxlo) hx
  have hpalOrd : Palindrome x := hp.trans hpal
  exact ⟨hh3, hj1, hQNat, x, hx0, hxlo, hx, hc, hpalOrd⟩

theorem zero_scale_return {h q : Nat} (e : CanonicalExit h q) (hz : e.z = 0)
    (j Q : Nat) (hj : 0 < j) (hQ0 : 0 < Q) (hQguard : Q < 10 ^ h * 10 ^ j)
    (hQ9 : Q % 9 = 2)
    (hreturn : step (ThirdStep.blockNumber h e.a e.b e.c) = (10 ^ h * 10 ^ j - 1) * Q) :
    3 ≤ h ∧ j = 1 ∧ Q = 11 * 10 ^ (h - 1) := by
  obtain ⟨hh, hj1, hQ, _⟩ := zero_scale_return_data e hz j Q hj hQ0 hQguard hQ9 hreturn
  exact ⟨hh, hj1, hQ⟩

end PaperX07Rigidity

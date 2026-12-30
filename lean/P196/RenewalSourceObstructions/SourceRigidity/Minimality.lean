import P196.RenewalSourceObstructions.SourceRigidity.Scalars

/-! Actual one- and two-addition exclusion for a larger X07 guard.
The guard's quotient residue permits a shorter argument than the separate
classification of every larger repunit divisor in the source report. -/

namespace PaperX07Rigidity.Minimality

open X07GuardBridge Lychrel196 DecimalQuantitativeMass

private theorem small_multiplier_exclusion (H T F Q : Int)
    (hH : 10 ≤ H) (hT : 10 ≤ T) (hF0 : 0 < F) (hF : F < 2 * H)
    (hQ0 : 0 < Q) (hH9 : H % 9 = 1) (hF9 : F % 9 = 2) (hQ9 : Q % 9 = 2)
    (he : (H - 1) * F = (H * T - 1) * Q) : False := by
  have hHT := Int.mul_le_mul_of_nonneg_left hT (show 0 ≤ H by omega)
  have hQF : Q < F := by
    by_cases hh : Q < F
    · exact hh
    · have hm := Int.mul_lt_mul_of_pos_right (show H - 1 < H * T - 1 by omega) hF0
      have hn := Int.mul_le_mul_of_nonneg_left (show F ≤ Q by omega)
        (show 0 ≤ H * T - 1 by omega)
      rw [← he] at hn
      omega
  let r := F - T * Q
  have hr : H * r = F - Q := by
    dsimp [r]
    simp only [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_assoc] at he ⊢
    omega
  have hr0 : 0 < r := by
    by_cases hh : 0 < r
    · exact hh
    · have hm := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ H by omega)
        (show r ≤ 0 by omega)
      omega
  have hr2 : r < 2 := by
    by_cases hh : r < 2
    · exact hh
    · have hm := Int.mul_le_mul_of_nonneg_left (show 2 ≤ r by omega)
        (show 0 ≤ H by omega)
      omega
  have hr1 : r = 1 := by omega
  rw [hr1, Int.mul_one] at hr
  omega

/-- No single ordinary addition from any guarded input reaches an X07
guard with a larger exponent. This does not even require that the step
is an exit or that its output is nonpalindromic. -/
theorem one_addition_no_larger_guard (h q k Q : Nat)
    (hg : Guarded h q) (hk : h < k) (hQ : Guarded k Q) :
    step ((10 ^ h - 1) * q) ≠ (10 ^ k - 1) * Q := by
  intro he
  obtain ⟨hm,hmh,hlo,hhi⟩ := guarded_digit_bounds h q hg
  have hh : 0 < h := by omega
  have hH : 10 ≤ 10 ^ h := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ h by omega)
  have hT : 10 ≤ 10 ^ (k-h) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ k-h by omega)
  have hp : 10 ^ k = 10 ^ h * 10 ^ (k-h) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hrev := paddedReverse_lt (decimalLength q) (10 ^ decimalLength q - q)
  have hf : quotientStep q < 2 * 10 ^ h := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) hmh
    unfold quotientStep
    omega
  have hf0 := quotientStep_gt q
  have hf9 := quotientStep_mod9 q hg.1 hg.2.2
  rw [guarded_step h q hg, hp] at he
  have heI := congrArg (fun x : Nat => (x : Int)) he
  have hminusH : ((10 ^ h - 1 : Nat) : Int) = (10 ^ h : Nat) - (1 : Int) := by omega
  have hminusK : ((10 ^ h * 10 ^ (k-h) - 1 : Nat) : Int) =
      (10 ^ h : Nat) * (10 ^ (k-h) : Nat) - (1 : Int) := by
    have hp0 : 0 < 10 ^ h * 10 ^ (k-h) := Nat.mul_pos (by omega) (by omega)
    omega
  simp only [Int.natCast_mul, hminusH, hminusK] at heI
  exact small_multiplier_exclusion (10 ^ h : Nat) (10 ^ (k-h) : Nat)
    (quotientStep q) Q (by omega) (by omega) (by omega) (by omega)
    (by have := hQ.1; omega) (by have := ten_pow_mod9 h; omega)
    (by omega) (by have := hQ.2.2; omega) heI

private theorem square_product (H k : Int) : H * (H * k) = k * (H * H) := by
  ac_rfl

private theorem second_quotient_bound (H T Q Z : Int) (hH : 100 ≤ H) (hT : 10 ≤ T)
    (hZ : Z < 11 * H * H) (he : Z = (H * T - 1) * Q) : Q < 2 * H := by
  by_cases hQ : Q < 2 * H
  · exact hQ
  · have hHT := Int.mul_le_mul_of_nonneg_left hT (show 0 ≤ H by omega)
    have hm := Int.mul_le_mul_of_nonneg_left (show 2 * H ≤ Q by omega)
      (show 0 ≤ H * T - 1 by omega)
    have hn := Int.mul_le_mul_of_nonneg_right (show 10 * H - 1 ≤ H * T - 1 by omega)
      (show 0 ≤ 2 * H by omega)
    rw [← he] at hm
    have hlo := Int.le_trans hn hm
    have hp := Int.mul_pos (show 0 < H by omega) (show 0 < 9 * H - 2 by omega)
    simp [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at hlo hp hZ
    rw [square_product] at hlo hp hZ
    omega

private theorem parameter_zero_or_nine (H C Q r : Int)
    (hH : 0 < H) (hC0 : 0 < C) (hC : C < 11 * H)
    (hQ0 : 0 < Q) (hQ : Q < 2 * H)
    (hH9 : H % 9 = 1) (hC9 : C % 9 = 2) (hQ9 : Q % 9 = 2)
    (he : H * r = C - Q) : r = 0 ∨ r = 9 := by
  have hrlo : -2 < r := by
    by_cases h : -2 < r
    · exact h
    · have hm := Int.mul_le_mul_of_nonneg_left (show r ≤ -2 by omega)
        (show 0 ≤ H by omega)
      omega
  have hrhi : r < 11 := by
    by_cases h : r < 11
    · exact h
    · have hm := Int.mul_le_mul_of_nonneg_left (show 11 ≤ r by omega)
        (show 0 ≤ H by omega)
      omega
  have hrmod := congrArg (fun x : Int => x % 9) he
  simp only [Int.mul_emod, Int.sub_emod, hH9, hC9, hQ9,
    Int.one_mul, Int.emod_emod] at hrmod
  omega

private theorem second_scalar_exclusion (H K U R T Q δ d P C c Z : Int)
    (hH : 100 ≤ H) (hK : 0 < K) (hT : 10 ≤ T) (hQ : 0 < Q)
    (hP : 0 < P) (hC0 : 0 < C) (hC : C < 11 * K) (hδ : δ < H)
    (hPδ : P + δ = 10 * d) (hCP : C + P = 11 * K)
    (hHU : H = U * K) (hKU : K = U * R) (hU : U = 1 ∨ 10 ≤ U)
    (hH9 : H % 9 = 1) (hC9 : C % 9 = 2) (hQ9 : Q % 9 = 2)
    (hH10 : H % 10 = 0) (hT10 : T % 10 = 0)
    (hK10 : K % 10 = 0) (hR10 : R % 10 = 0)
    (hval : C = U * c) (hc10 : c % 10 ≠ 0)
    (hlead : (δ % 10) * H ≤ 10 * d)
    (hZ : Z = 11 * H * H - (H - 1) * P - 11 * K)
    (he : Z = (H * T - 1) * Q) : False := by
  have hUK : 1 ≤ U := by rcases hU with h | h <;> omega
  have hKH : K ≤ H := by
    have hm := Int.mul_le_mul_of_nonneg_right hUK (show 0 ≤ K by omega)
    rw [← hHU] at hm
    simpa using hm
  have hZhi : Z < 11 * H * H := by
    have hm := Int.mul_pos (show 0 < H - 1 by omega) hP
    omega
  have hQhi := second_quotient_bound H T Q Z hH hT hZhi he
  let r := 11 * H - P - T * Q
  have hr : H * r = C - Q := by
    dsimp [r]
    simp only [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_assoc] at hZ he ⊢
    have hcomm : H * (11 * H) = 11 * (H * H) := by ac_rfl
    rw [hcomm]
    omega
  have hrs := parameter_zero_or_nine H C Q r (by omega) hC0 (by omega)
    hQ hQhi hH9 hC9 hQ9 hr
  rcases hU with hU | hU
  · have hHK : H = K := by simpa only [hU, Int.one_mul] using hHU
    have hCPH : C + P = 11 * H := by omega
    rcases hrs with hz | hn
    · rw [hz, Int.mul_zero] at hr
      have hrdef : 0 = 11 * H - P - T * Q := hz.symm
      have hm := Int.mul_le_mul_of_nonneg_right hT (show 0 ≤ Q by omega)
      omega
    · have hrdef : 9 = 11 * H - P - T * Q := hn.symm
      have htq : (T * Q) % 10 = 0 := by simp [Int.mul_emod, hT10]
      have hδ9 : δ % 10 = 9 := by omega
      rw [hδ9] at hlead
      rw [hn] at hr
      omega
  · have h10K : 10 * K ≤ H := by
      have hm := Int.mul_le_mul_of_nonneg_right hU (show 0 ≤ K by omega)
      rwa [← hHU] at hm
    have hz : r = 0 := by
      rcases hrs with hz | hn
      · exact hz
      · rw [hn] at hr
        omega
    rw [hz, Int.mul_zero] at hr
    have hQC : Q = C := by omega
    have hrdef : 0 = 11 * H - P - T * Q := hz.symm
    have hd : (T - 1) * C = 11 * (H - K) := by
      rw [hQC] at hrdef
      simp only [Int.sub_mul, Int.one_mul, Int.mul_sub]
      omega
    have hfactor : U * ((T - 1) * c) = U * (11 * (K - R)) := by
      calc
        _ = (T - 1) * C := by rw [hval]; ac_rfl
        _ = 11 * (H - K) := hd
        _ = _ := by
          have hx : H - K = U * (K - R) := by rw [Int.mul_sub]; omega
          rw [hx]
          ac_rfl
    have hcancel := Int.eq_of_mul_eq_mul_left (show U ≠ 0 by omega) hfactor
    have hm := congrArg (fun x : Int => x % 10) hcancel
    have ht1 : (T - 1) % 10 = 9 := by omega
    have hkr : (K - R) % 10 = 0 := by omega
    dsimp only at hm
    rw [Int.mul_emod (T-1) c 10, ht1, Int.mul_emod 11 (K-R) 10, hkr] at hm
    simp only [Int.mul_zero, Int.zero_emod] at hm
    omega

/-- From an actual nonpalindromic last guarded input, the second ordinary
addition cannot reach an X07 guard at any larger exponent. Every trailing
zero case is included, and every scalar equation below comes from the
actual padded reversal and schoolbook second-step formula. -/
theorem two_additions_no_larger_guard (h q k Q : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q) :
    step (step ((10 ^ h - 1) * q)) ≠ (10 ^ k - 1) * Q := by
  intro he
  obtain ⟨hh,hqlo,hA,hless,hδ0,hδH,hδ9,hY⟩ := actual_exit_data h q hg hexit hn
  let A := 10 ^ h - q
  let δ := paddedReverse h A - A
  change A < 10 ^ h at hA
  change A < paddedReverse h A at hless
  change 0 < δ at hδ0
  change δ < 10 ^ h at hδH
  change δ % 9 = 0 at hδ9
  obtain ⟨z,u,hu,hu10,hδU⟩ := decimal_valuation δ hδ0
  obtain ⟨hw,_,_,_,_,_,_⟩ := mirror_difference_reverse_bounds h A z u
    hA hless hu hu10 hδU
  obtain ⟨hP0,hP10K,hKC,hC11K,hPδ,hCP,hP9,hC9,hCmod,
    p,c,hp0,hp10,hc0,hc10,hPeq,hCeq⟩ := mirror_scalar_data h A z u
      hA hless hu hu10 hδU hδ9
  let H := 10 ^ h
  let K := 10 ^ (h-z)
  let U := 10 ^ z
  let R := 10 ^ (h-2*z)
  let T := 10 ^ (k-h)
  let d := paddedReverse h δ
  let P := 10 * d - δ
  let C := 11 * K - P
  change 0 < P at hP0
  change K < C at hKC
  change C < 11 * K at hC11K
  change P + δ = 10 * d at hPδ
  change C + P = 11 * K at hCP
  change C % 9 = 2 at hC9
  change C = U * c at hCeq
  have hH100 : 100 ≤ H := by
    exact Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 2 ≤ h)
  have hKpos : 0 < K := Nat.pow_pos (by decide)
  have hT10 : 10 ≤ T := by
    exact Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ k-h)
  have hHU : H = U * K := by
    dsimp [H,U,K]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hKU : K = U * R := by
    dsimp [K,U,R]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hUs : U = 1 ∨ 10 ≤ U := by
    by_cases hz : z = 0
    · left; simp [U,hz]
    · right
      exact Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ z)
  have hH9 := ten_pow_mod9 h
  have hHu := ten_power_units h hh
  have hTu := ten_power_units (k-h) (by omega)
  have hKu := ten_power_units (h-z) (by omega)
  have hRu := ten_power_units (h-2*z) (by omega)
  change H % 9 = 1 at hH9
  change H % 10 = 0 at hHu
  change T % 10 = 0 at hTu
  change K % 10 = 0 at hKu
  change R % 10 = 0 at hRu
  have hlead := (reverse_leading_scaled h δ hh).1
  change (δ % 10) * H ≤ 10 * d at hlead
  have hleadI := Int.ofNat_le.mpr hlead
  simp only [Int.natCast_mul, Int.ofNat_emod] at hleadI
  have hHUI := congrArg (fun x : Nat => (x : Int)) hHU
  have hKUI := congrArg (fun x : Nat => (x : Int)) hKU
  have hCeqI := congrArg (fun x : Nat => (x : Int)) hCeq
  simp only [Int.natCast_mul] at hHUI hKUI hCeqI
  have hPI : 10 * (paddedReverse h δ : Int) - (δ : Int) = (P : Int) := by
    change 10 * (d : Int) - (δ : Int) = (P : Int)
    omega
  have hZ := actual_second_step h δ z u hw hδ0 hδH hu hu10 hδU
  rw [hPI] at hZ
  change (step ((H-1)*(H+1+δ)) : Int) =
    11 * (H : Int) * H - ((H : Int)-1)*P - 11*K at hZ
  rw [hY] at he
  change step ((H-1)*(H+1+δ)) = (10^k-1)*Q at he
  have hpow : 10^k = H*T := by
    dsimp [H,T]
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow] at he
  have heI := congrArg (fun x : Nat => (x : Int)) he
  have hmul0 : 0 < H*T := Nat.mul_pos (by omega) (by omega)
  have hsub : ((H*T-1 : Nat) : Int) = (H : Int)*T-1 := by omega
  simp only [Int.natCast_mul,hsub] at heI
  exact second_scalar_exclusion H K U R T Q δ d P C c (step ((H-1)*(H+1+δ)))
    (by omega) (by omega) (by omega) (by have := hQ.1; omega)
    (by omega) (by omega) (by omega) (by change δ < H at hδH; omega)
    (by omega) (by omega) hHUI hKUI
    (by rcases hUs with h | h; left; omega; right; omega)
    (by omega) (by omega) (by have := hQ.2.2; omega)
    (by omega) (by omega) (by omega) (by omega) hCeqI (by omega) hleadI hZ heI

/-- A nonpalindromic exit needs at least three additions, counting that
exit, before it can return to a guard of larger exponent. -/
theorem no_guard_return_before_three (h q k Q t : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q) (ht : 1 ≤ t) (ht3 : t < 3) :
    orbit ((10 ^ h - 1) * q) t ≠ (10 ^ k - 1) * Q := by
  have hcases : t = 1 ∨ t = 2 := by omega
  rcases hcases with rfl | rfl
  · exact one_addition_no_larger_guard h q k Q hg hk hQ
  · exact two_additions_no_larger_guard h q k Q hg hexit hn hk hQ

#print axioms one_addition_no_larger_guard
#print axioms two_additions_no_larger_guard
#print axioms no_guard_return_before_three

end PaperX07Rigidity.Minimality

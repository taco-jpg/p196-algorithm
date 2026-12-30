import P196.RenewalSourceObstructions.SourceRigidity.Canonical

/-! Unrestricted second-step divisor elimination: no quotient charge guard. -/
namespace PaperX07SecondDivisors

private theorem square_product (H k : Int) : H * (H * k) = k * (H * H) := by ac_rfl

theorem second_quotient_upper (H T Q Z : Int) (hH : 100 ≤ H) (hT : 10 ≤ T)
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
    simp [Int.mul_sub,Int.sub_mul,Int.mul_one,Int.one_mul,
      Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at hlo hp hZ
    rw [square_product] at hlo hp hZ
    omega

theorem parameter_five (H Q δ d P C r : Int)
    (hH : 100≤H) (hQ : 0<Q) (hδ0 : 0<δ) (hδ : δ<H)
    (hPδ : P+δ=10*d) (hCP : C+P=11*H) (hr : H*r=C-Q)
    (hr0 : 0<r) (hr9 : r≤9) (hgain : 9*Q≤(H-1)*r)
    (hlead : r*H≤10*d) (hleadHi : 10*d<(r+1)*H) : r=5 := by
  have hc : r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc <;> subst r <;> omega

theorem second_factor_constraints (H K U R T Q δ d P C c u Z : Int)
    (hH : 100 ≤ H) (hK : 0 < K) (hT : 10 ≤ T) (hTc : T = 10 ∨ 100 ≤ T)
    (hQ : 0 < Q) (hP : 0 < P) (hC0 : 0 < C) (hC : C < 11 * K)
    (hδ0 : 0 < δ) (hδ : δ < H)
    (hPδ : P + δ = 10*d) (hCP : C+P=11*K)
    (hHU : H=U*K) (hKU : K=U*R) (hUs : U=1 ∨ 10≤U)
    (hUunits : U=1 ∨ U%10=0)
    (hH10 : H%10=0) (hT10 : T%10=0) (hK10 : K%10=0) (hR10 : R%10=0)
    (hval : C=U*c) (hc10 : c%10≠0) (hδval : δ=U*u) (hu10 : u%10≠0)
    (hlead : (δ%10)*H ≤ 10*d) (hleadHi : 10*d < (δ%10+1)*H)
    (hδlower : δ%10=5 → 4*H<10*δ)
    (hZ : Z+H*P+C=11*H*H) (he : Z=(H*T-1)*Q) :
    U=1 ∧ T=10 ∧ δ%10=5 ∧ 9*Q=5*(H-1) ∧ 9*C=5*(10*H-1) := by
  have hUK : 1 ≤ U := by rcases hUs with h | h <;> omega
  have hKH : K ≤ H := by
    have hm := Int.mul_le_mul_of_nonneg_right hUK (show 0 ≤ K by omega)
    rw [← hHU] at hm
    simpa using hm
  have hHP := Int.mul_pos (show 0 < H by omega) hP
  have hZhi : Z < 11*H*H := by omega
  have hQhi := second_quotient_upper H T Q Z hH hT hZhi he
  let r := 11*H-P-T*Q
  have hr : H*r=C-Q := by
    dsimp [r]
    simp only [Int.mul_sub,Int.sub_mul,Int.one_mul,Int.mul_assoc] at he hZ ⊢
    have hh : H*(11*H)=11*(H*H) := by ac_rfl
    rw [hh]
    omega
  have hrmod : r%10=δ%10 := by
    have htq : (T*Q)%10=0 := by simp [Int.mul_emod,hT10]
    dsimp [r]
    omega
  have hU1 : U=1 := by
    rcases hUs with h | hU
    · exact h
    · have h10K : 10*K ≤ H := by
        have hm := Int.mul_le_mul_of_nonneg_right hU (show 0 ≤ K by omega)
        rwa [← hHU] at hm
      have hrlo : -2<r := by
        by_cases hh : -2<r
        · exact hh
        · have hm := Int.mul_le_mul_of_nonneg_left (show r≤-2 by omega) (show 0≤H by omega)
          omega
      have hrhi : r<2 := by
        by_cases hh : r<2
        · exact hh
        · have hm := Int.mul_le_mul_of_nonneg_left (show 2≤r by omega) (show 0≤H by omega)
          omega
      have hU10 : U%10=0 := by
        rcases hUunits with h | h
        · omega
        · exact h
      have hδ10 : δ%10=0 := by rw [hδval,Int.mul_emod,hU10]; simp
      have hz : r=0 := by omega
      have hQC : Q=C := by rw [hz,Int.mul_zero] at hr; omega
      have hrdef : 0=11*H-P-T*Q := hz.symm
      have hd : (T-1)*C=11*(H-K) := by
        rw [hQC] at hrdef
        simp only [Int.sub_mul,Int.one_mul,Int.mul_sub]
        omega
      have hfactor : U*((T-1)*c)=U*(11*(K-R)) := by
        calc
          _ = (T-1)*C := by rw [hval]; ac_rfl
          _ = 11*(H-K) := hd
          _ = _ := by
            have hx : H-K=U*(K-R) := by rw [Int.mul_sub]; omega
            rw [hx]
            ac_rfl
      have hcancel := Int.eq_of_mul_eq_mul_left (show U≠0 by omega) hfactor
      have hm := congrArg (fun x : Int => x%10) hcancel
      have ht1 : (T-1)%10=9 := by omega
      have hkr : (K-R)%10=0 := by omega
      dsimp only at hm
      rw [Int.mul_emod (T-1) c 10,ht1,Int.mul_emod 11 (K-R) 10,hkr] at hm
      simp only [Int.mul_zero,Int.zero_emod] at hm
      omega
  have hHK : H=K := by simpa only [hU1,Int.one_mul] using hHU
  have hδunit : δ%10≠0 := by
    have hδu : δ=u := by simpa only [hU1,Int.one_mul] using hδval
    rw [hδu]
    exact hu10
  have hrdef : r=11*H-P-T*Q := rfl
  have hgain : (T-1)*Q=(H-1)*r := by
    simp only [Int.sub_mul,Int.one_mul]
    omega
  have hrpos : 0<r := by
    by_cases hh : 0<r
    · exact hh
    · have hl := Int.mul_pos (show 0<T-1 by omega) hQ
      have hm := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤H-1 by omega) (show r≤0 by omega)
      omega
  have hrhi : r<11 := by
    by_cases hh : r<11
    · exact hh
    · have hm := Int.mul_le_mul_of_nonneg_left (show 11≤r by omega) (show 0≤H by omega)
      omega
  have hr9 : r≤9 := by omega
  have hfdigit : δ%10=r := by omega
  have hQgain : 9*Q ≤ (H-1)*r := by
    have hm := Int.mul_le_mul_of_nonneg_right (show 9≤T-1 by omega) (show 0≤Q by omega)
    rwa [hgain] at hm
  rw [hfdigit] at hlead hleadHi
  have hr5 : r=5 := parameter_five H Q δ d P C r hH hQ hδ0 hδ hPδ
    (by omega) hr hrpos hr9 hQgain hlead hleadHi
  have hf5 : δ%10=5 := by omega
  have hlow := hδlower hf5
  rw [hr5] at hgain hr hQgain hleadHi
  have hT10exact : T=10 := by
    rcases hTc with h | hlarge
    · exact h
    · have hm := Int.mul_le_mul_of_nonneg_right (show 90≤T-1 by omega) (show 0≤Q by omega)
      rw [hgain] at hm
      omega
  refine ⟨hU1,hT10exact,hf5,?_,?_⟩
  · rw [hT10exact] at hgain
    omega
  · rw [hT10exact] at hgain
    omega

end PaperX07SecondDivisors

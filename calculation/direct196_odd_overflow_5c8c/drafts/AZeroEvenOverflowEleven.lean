import P196.Foundations.LychrelDigitSums

/-!
The local even-width overflow middle for the surviving follower-eleven tail.
The source coefficient7 or16 and its actual incoming carry1 determine the
same image's adjacent and central coefficients. No image carry restriction
or independent reflected carry is needed.
-/
namespace Direct196Overflow.AZeroEvenOverflowEleven
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

private theorem near_scalar (b x l c h v : Nat)
    (hb : b = 7 ∨ b = 16) (hx : x ≤ 18)
    (hl : l = (b + 1) / 10)
    (hc : c = (x + l) / 10)
    (hh : h = (x + c) / 10)
    (hv : v = (x + l) % 10 + (b + h) % 10) :
    v = (x + c) % 10 + 7 := by
  rcases hb with hb | hb
  · rw [hb] at hl hv
    have hlzero : l = 0 := by omega
    rw [hlzero] at hc hv
    by_cases hxsmall : x < 10
    · have hczero : c = 0 := by omega
      rw [hczero] at hh ⊢
      have hhzero : h = 0 := by omega
      rw [hhzero] at hv
      omega
    · have hcone : c = 1 := by omega
      rw [hcone] at hh ⊢
      have hhone : h = 1 := by omega
      rw [hhone] at hv
      omega
  · rw [hb] at hl hv
    have hlone : l = 1 := by omega
    rw [hlone] at hc hv
    by_cases hxsmall : x < 9
    · have hczero : c = 0 := by omega
      rw [hczero] at hh ⊢
      have hhzero : h = 0 := by omega
      rw [hhzero] at hv
      omega
    · have hcone : c = 1 := by omega
      rw [hcone] at hh ⊢
      have hhone : h = 1 := by omega
      rw [hhone] at hv
      omega

/-- Both output coefficients come from the SAME complete overflowing row.
The bounded parameter is the actual normalized source-centre digit. -/
theorem overflow_eleven_tail_middle_shift
    (q r : Nat → Nat) (k : Nat)
    (hk : 2 ≤ k)
    (hq : Admissible (2 * k) q)
    (hcq : DecimalDigits.carry q (2 * k) = 1)
    (hnext : ∀ i, i < 2 * k + 1 → nextColumns q (2 * k) i = r i)
    (hb : q (k - 2) = 7 ∨ q (k - 2) = 16)
    (hlo : DecimalDigits.carry q (k - 2) = 1) :
    ∃ u : Nat, u ≤ 9 ∧ r (k - 1) = u + 7 ∧ r k = 2 * u := by
  have bm1 : k - 1 < 2 * k := by omega
  have bk : k < 2 * k := by omega
  have bp1 : k + 1 < 2 * k := by omega
  have rm1 : k - 1 < 2 * k + 1 := by omega
  have rk : k < 2 * k + 1 := by omega
  have im2 : k - 2 + 1 = k - 1 := by omega
  have im1 : k - 1 + 1 = k := by omega
  have qreflect0 : 2 * k - 1 - k = k - 1 := by omega
  have qreflect1 : 2 * k - 1 - (k + 1) = k - 2 := by omega
  have qmirror1 : 2 * k - (k - 1) = k + 1 := by omega
  have qmirror0 : 2 * k - k = k := by omega
  let b := q (k - 2)
  let x := q (k - 1)
  have hx : x ≤ 18 := hq.2.2.1 (k - 1) bm1
  have qk : q k = x := by
    have h := hq.2.2.2.1 k bk
    simpa only [qreflect0] using h
  have qk1 : q (k + 1) = b := by
    have h := hq.2.2.2.1 (k + 1) bp1
    simpa only [qreflect1] using h
  have cprev : DecimalDigits.carry q (k - 1) = (b + 1) / 10 := by
    have h : DecimalDigits.carry q ((k - 2) + 1) = (b + 1) / 10 := by
      change (b + DecimalDigits.carry q (k - 2)) / 10 = _
      rw [hlo]
    simpa only [im2] using h
  have cmid : DecimalDigits.carry q k =
      (x + DecimalDigits.carry q (k - 1)) / 10 := by
    have h : DecimalDigits.carry q ((k - 1) + 1) =
        (x + DecimalDigits.carry q (k - 1)) / 10 := rfl
    simpa only [im1] using h
  have cnext : DecimalDigits.carry q (k + 1) =
      (x + DecimalDigits.carry q k) / 10 := by
    change (q k + DecimalDigits.carry q k) / 10 = _
    rw [qk]
  have rnear : r (k - 1) =
      (x + DecimalDigits.carry q (k - 1)) % 10 +
        (b + DecimalDigits.carry q (k + 1)) % 10 := by
    have h := folded_emission_overflow q (2 * k) (k - 1) bm1 hcq
    rw [hnext (k - 1) rm1,qmirror1] at h
    simpa only [extended,if_pos bp1,output,qk1] using h
  have rmid : r k = 2 * ((x + DecimalDigits.carry q k) % 10) := by
    have h := folded_emission_overflow q (2 * k) k bk hcq
    rw [hnext k rk,qmirror0] at h
    simp only [extended,if_pos bk,output,qk] at h
    simpa only [Nat.two_mul] using h
  refine ⟨(x + DecimalDigits.carry q k) % 10, ?_, ?_, rmid⟩
  · omega
  · exact near_scalar b x (DecimalDigits.carry q (k - 1))
      (DecimalDigits.carry q k) (DecimalDigits.carry q (k + 1))
      (r (k - 1)) hb hx cprev cmid cnext rnear

#print axioms overflow_eleven_tail_middle_shift
end Direct196Overflow.AZeroEvenOverflowEleven

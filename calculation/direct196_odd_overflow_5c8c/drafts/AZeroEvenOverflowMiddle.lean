import P196.Foundations.LychrelDigitSums

/-!
The local even-width overflow middle for the surviving follower-zero tail.
Both complete rows and their actual transition remain explicit.  Only the
source coefficient0 or9, its incoming carry1, and the image's reflected
zero carry are needed; the earlier16 and image7,7 facts are redundant here.
-/
namespace Direct196Overflow.AZeroEvenOverflowMiddle
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

private theorem middle_scalar (b x l c h v w : Nat)
    (hb : b = 0 ∨ b = 9) (hx : x ≤ 18)
    (hl : l = (b + 1) / 10)
    (hc : c = (x + l) / 10)
    (hh : h = (x + c) / 10)
    (hv : v = (x + l) % 10 + (b + h) % 10)
    (hw : w = 2 * ((x + c) % 10))
    (hvbound : v ≤ 9) :
    w = 2 * v := by
  rcases hb with hb | hb
  · rw [hb] at hl hv
    have hlzero : l = 0 := by omega
    rw [hlzero] at hc hv
    by_cases hxsmall : x < 10
    · have hczero : c = 0 := by omega
      rw [hczero] at hh hw
      have hhzero : h = 0 := by omega
      rw [hhzero] at hv
      omega
    · have hcone : c = 1 := by omega
      rw [hcone] at hh hw
      have hhone : h = 1 := by omega
      rw [hhone] at hv
      omega
  · rw [hb] at hl hv
    have hlone : l = 1 := by omega
    rw [hlone] at hc hv
    by_cases hxsmall : x < 9
    · have hczero : c = 0 := by omega
      rw [hczero] at hh hw
      have hhzero : h = 0 := by omega
      rw [hhzero] at hv
      omega
    · have hcone : c = 1 := by omega
      rw [hcone] at hh hw
      have hhone : h = 1 := by omega
      rw [hhone] at hv
      omega

/-- In the same actual overflowing row, a0-or9 coefficient immediately
outside the central pair with incoming carry1 yields image middle2*v,
provided the actual reflected image carry is0.  No centre census or
independent carry choice is used. -/
theorem overflow_zero_tail_middle_double
    (q r : Nat → Nat) (k : Nat)
    (hk : 2 ≤ k)
    (hq : Admissible (2 * k) q)
    (hr : Admissible (2 * k + 1) r)
    (hcq : DecimalDigits.carry q (2 * k) = 1)
    (hnext : ∀ i, i < 2 * k + 1 → nextColumns q (2 * k) i = r i)
    (hb : q (k - 2) = 0 ∨ q (k - 2) = 9)
    (hlo : DecimalDigits.carry q (k - 2) = 1)
    (hhigh : DecimalDigits.carry r (k + 2) = 0) :
    r (k - 1) ≤ 9 ∧ r k = 2 * r (k - 1) := by
  have bm2 : k - 2 < 2 * k := by omega
  have bm1 : k - 1 < 2 * k := by omega
  have bk : k < 2 * k := by omega
  have bp1 : k + 1 < 2 * k := by omega
  have rm1 : k - 1 < 2 * k + 1 := by omega
  have rk : k < 2 * k + 1 := by omega
  have rp1 : k + 1 < 2 * k + 1 := by omega
  have im2 : k - 2 + 1 = k - 1 := by omega
  have im1 : k - 1 + 1 = k := by omega
  have ip1 : k + 1 + 1 = k + 2 := by omega
  have qreflect0 : 2 * k - 1 - k = k - 1 := by omega
  have qreflect1 : 2 * k - 1 - (k + 1) = k - 2 := by omega
  have rreflect1 : 2 * k + 1 - 1 - (k + 1) = k - 1 := by omega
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
  have rmirror : r (k + 1) = r (k - 1) := by
    have h := hr.2.2.2.1 (k + 1) rp1
    simpa only [rreflect1] using h
  have imagecut : 0 =
      (r (k - 1) + DecimalDigits.carry r (k + 1)) / 10 := by
    have h : DecimalDigits.carry r ((k + 1) + 1) =
        (r (k - 1) + DecimalDigits.carry r (k + 1)) / 10 := by
      change (r (k + 1) + DecimalDigits.carry r (k + 1)) / 10 = _
      rw [rmirror]
    simpa only [ip1,hhigh] using h
  have hv : r (k - 1) ≤ 9 := by omega
  refine ⟨hv,?_⟩
  exact middle_scalar b x (DecimalDigits.carry q (k - 1))
    (DecimalDigits.carry q k) (DecimalDigits.carry q (k + 1))
    (r (k - 1)) (r k) hb hx cprev cmid cnext rnear rmid hv

#print axioms overflow_zero_tail_middle_double
end Direct196Overflow.AZeroEvenOverflowMiddle

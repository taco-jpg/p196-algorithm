import P196.Direct196Overflow.AZeroTailBinaryCenter

/-!
The same even-width second predecessor at the next A boundary.
The two fixed tail entries are followed by one genuine middle coefficient.
Both outgoing maps are retained; the bounded arithmetic never chooses a
separate reflected carry or a different physical middle.
-/
namespace Direct196Overflow.AZeroEvenMiddle
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

private def nearImage (b x : Nat) : Nat :=
  (x + b / 10) % 10 + (b + (x + (x + b / 10) / 10) / 10) % 10
private def middleImage (b x : Nat) : Nat :=
  2 * ((x + (x + b / 10) / 10) % 10)
private def middleOutput (b x : Nat) : Nat :=
  2 * ((middleImage b x + (nearImage b x + 1) / 10) % 10)

private theorem scalar_binary_middle (b x : Nat)
    (hb : b = 5 ∨ b = 14) (hx : x ≤ 18)
    (hs : middleOutput b x = 0 ∨ middleOutput b x = 11) :
    x = 0 ∨ (b = 14 ∧ x = 9) := by
  have h5 : ∀ x : Fin 19,
      (middleOutput 5 x.val = 0 ∨ middleOutput 5 x.val = 11) →
      x.val = 0 := by
    decide +kernel
  have h14 : ∀ x : Fin 19,
      (middleOutput 14 x.val = 0 ∨ middleOutput 14 x.val = 11) →
      (x.val = 0 ∨ x.val = 9) := by
    decide +kernel
  rcases hb with hb | hb
  · rw [hb] at hs
    exact Or.inl (h5 ⟨x,by omega⟩ hs)
  · rw [hb] at hs
    rcases h14 ⟨x,by omega⟩ hs with hx0 | hx9
    · exact Or.inl hx0
    · exact Or.inr ⟨hb,hx9⟩

private theorem fixed_carry (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L)
    (hv : q i = 5 ∨ q i = 14) :
    DecimalDigits.carry q (i + 1) = q i / 10 := by
  have hb := carry_bounded q L ha.2.2.1 i (by omega)
  change (q i + DecimalDigits.carry q i) / 10 = q i / 10
  rcases hv with h5 | h14
  · rw [h5]
    omega
  · rw [h14]
    omega

/-- The actual central coefficient must be0, except that a preceding14
also allows9. The complete source and its two images are the same rows. -/
theorem binary_middle_source_cases (q r s : Nat → Nat) (k : Nat)
    (hk : 3 ≤ k)
    (hq : Admissible (2 * k) q)
    (hr : Admissible (2 * k + 1) r)
    (hcq : DecimalDigits.carry q (2 * k) = 1)
    (hcr : DecimalDigits.carry r (2 * k + 1) = 0)
    (hnext : ∀ i, i < 2 * k + 1 → nextColumns q (2 * k) i = r i)
    (hafter : ∀ i, i < 2 * k + 1 → nextColumns r (2 * k + 1) i = s i)
    (hbinary : ∀ i, i < 2 * k + 1 → s i = 0 ∨ s i = 11)
    (hA : q (k - 3) = 5 ∨ q (k - 3) = 14)
    (hB : q (k - 2) = 5 ∨ q (k - 2) = 14) :
    q (k - 1) = 0 ∨ (q (k - 2) = 14 ∧ q (k - 1) = 9) := by
  let a := q (k - 3)
  let b := q (k - 2)
  let x := q (k - 1)
  have hx : x ≤ 18 := hq.2.2.1 (k - 1) (by omega)
  have qk : q k = x := by
    have h := hq.2.2.2.1 k (by omega)
    simpa only [show 2 * k - 1 - k = k - 1 by omega] using h
  have qk1 : q (k + 1) = b := by
    have h := hq.2.2.2.1 (k + 1) (by omega)
    simpa only [show 2 * k - 1 - (k + 1) = k - 2 by omega] using h
  have qk2 : q (k + 2) = a := by
    have h := hq.2.2.2.1 (k + 2) (by omega)
    simpa only [show 2 * k - 1 - (k + 2) = k - 3 by omega] using h
  have cq2 : DecimalDigits.carry q (k - 2) = a / 10 := by
    have h := fixed_carry q (2 * k) (k - 3) hq (by omega) hA
    simpa only [show k - 3 + 1 = k - 2 by omega] using h
  have cq1 : DecimalDigits.carry q (k - 1) = b / 10 := by
    have h := fixed_carry q (2 * k) (k - 2) hq (by omega) hB
    simpa only [show k - 2 + 1 = k - 1 by omega] using h
  have cq0 : DecimalDigits.carry q k = (x + b / 10) / 10 := by
    have h : DecimalDigits.carry q ((k - 1) + 1) =
        (x + b / 10) / 10 := by
      change (x + DecimalDigits.carry q (k - 1)) / 10 = _
      rw [cq1]
    simpa only [show k - 1 + 1 = k by omega] using h
  have cqa : DecimalDigits.carry q (k + 1) =
      (x + (x + b / 10) / 10) / 10 := by
    change (q k + DecimalDigits.carry q k) / 10 = _
    rw [qk,cq0]
  have cqb : DecimalDigits.carry q (k + 2) = b / 10 := by
    have hv : q (k + 1) = 5 ∨ q (k + 1) = 14 := by
      rw [qk1]
      exact hB
    have h := fixed_carry q (2 * k) (k + 1) hq (by omega) hv
    simpa only [show k + 1 + 1 = k + 2 by omega,qk1] using h
  have rfirst : r (k - 2) = 10 := by
    have he := folded_emission_overflow q (2 * k) (k - 2) (by omega) hcq
    rw [show 2 * k - (k - 2) = k + 2 by omega] at he
    have h := (hnext (k - 2) (by omega)).symm.trans he
    simp only [extended,if_pos (show k + 2 < 2 * k by omega),output,
      cq2,qk2,cqb] at h
    change r (k - 2) = (b + a / 10) % 10 + (a + b / 10) % 10 at h
    rcases hA with ha | ha <;> rcases hB with hb | hb <;>
      simp only [a,b,ha,hb,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at h <;>
      exact h
  have rnear : r (k - 1) = nearImage b x := by
    have he := folded_emission_overflow q (2 * k) (k - 1) (by omega) hcq
    rw [show 2 * k - (k - 1) = k + 1 by omega] at he
    have h := (hnext (k - 1) (by omega)).symm.trans he
    simpa only [extended,if_pos (show k + 1 < 2 * k by omega),output,
      cq1,qk1,cqa,nearImage,x] using h
  have rmid : r k = middleImage b x := by
    have he := folded_emission_overflow q (2 * k) k (by omega) hcq
    rw [show 2 * k - k = k by omega] at he
    have h := (hnext k (by omega)).symm.trans he
    simp only [extended,if_pos (show k < 2 * k by omega),output,
      qk,cq0] at h
    simpa only [middleImage,Nat.two_mul] using h
  have crnear : DecimalDigits.carry r (k - 1) = 1 := by
    have hb := carry_bounded r (2 * k + 1) hr.2.2.1 (k - 2) (by omega)
    have h : DecimalDigits.carry r ((k - 2) + 1) = 1 := by
      change (r (k - 2) + DecimalDigits.carry r (k - 2)) / 10 = 1
      rw [rfirst]
      omega
    simpa only [show k - 2 + 1 = k - 1 by omega] using h
  have crmid : DecimalDigits.carry r k = (nearImage b x + 1) / 10 := by
    have h : DecimalDigits.carry r ((k - 1) + 1) =
        (nearImage b x + 1) / 10 := by
      change (r (k - 1) + DecimalDigits.carry r (k - 1)) / 10 = _
      rw [rnear,crnear]
    simpa only [show k - 1 + 1 = k by omega] using h
  have smid : s k = middleOutput b x := by
    have he := folded_emission_no_overflow r (2 * k + 1) k
      (by omega) hr.2.2.2.1 hcr
    have h := (hafter k (by omega)).symm.trans he
    rw [show 2 * k + 1 - 1 - k = k by omega,rmid,crmid] at h
    simpa only [middleOutput,Nat.two_mul] using h
  have hmid := hbinary k (by omega)
  rw [smid] at hmid
  exact scalar_binary_middle b x hB hx hmid

private theorem scalar_previous_cases
    (u v w a b x l₁ l₂ c h₂ h₁ : Nat)
    (hu : u ≤ 18) (hv : v ≤ 18) (hw : w ≤ 18)
    (hl₁ : l₁ ≤ 1) (hl₂ : l₂ ≤ 1) (hc : c ≤ 1)
    (hh₂ : h₂ ≤ 1) (hh₁ : h₁ ≤ 1)
    (el₁ : l₁ = u / 10)
    (el₂ : l₂ = (v + l₁) / 10)
    (ec : c = (w + l₂) / 10)
    (eh₂ : h₂ = (w + c) / 10)
    (eh₁ : h₁ = (v + h₂) / 10)
    (eouter : (u + h₁) / 10 = 0)
    (ea : a = u % 10 + (u + h₁) % 10)
    (eb : b = (v + l₁) % 10 + (v + h₂) % 10)
    (ex : x = (w + l₂) % 10 + (w + c) % 10)
    (ha : a = 5 ∨ a = 14) (hb : b = 5 ∨ b = 14)
    (hx : x = 0 ∨ (b = 14 ∧ x = 9)) :
    (u = 2 ∧ 12 ≤ v) ∨ (a = 14 ∧ b = 14 ∧ x = 0) := by
  have hu9 : u ≤ 9 := by omega
  have hlzero : l₁ = 0 := by omega
  have ealinear : a = 2 * u + h₁ := by omega
  rcases ha with ha5 | ha14
  · have hu2 : u = 2 := by omega
    have hh1 : h₁ = 1 := by omega
    have hv12 : 12 ≤ v := by
      rcases hb with hb5 | hb14 <;> omega
    exact Or.inl ⟨hu2,hv12⟩
  · have hu7 : u = 7 := by omega
    have hh1 : h₁ = 0 := by omega
    have hv9 : v ≤ 9 := by omega
    have hllzero : l₂ = 0 := by omega
    have eblinear : b = 2 * v + h₂ := by omega
    rcases hb with hb5 | hb14
    · have hv2 : v = 2 := by omega
      have hh2 : h₂ = 1 := by omega
      have hx0 : x = 0 := by omega
      omega
    · have hv7 : v = 7 := by omega
      have hh2 : h₂ = 0 := by omega
      have hw9 : w ≤ 9 := by omega
      have hczero : c = 0 := by omega
      have exlinear : x = 2 * w := by omega
      have hx0 : x = 0 := by omega
      exact Or.inr ⟨ha14,hb14,hx0⟩

/-- At this boundary, the same nongrowing predecessor either has the
incompatible adjacent pair2 followed by at least12, or its image has
the all-even terminal triple14,14,0. -/
theorem previous_middle_source_cases (q r : Nat → Nat) (k : Nat)
    (hk : 4 ≤ k) (hq : Admissible (2 * k) q)
    (hcq : DecimalDigits.carry q (2 * k) = 0)
    (hnext : ∀ i, i < 2 * k → nextColumns q (2 * k) i = r i)
    (hqzero : q (k - 4) = 0) (hrzero : r (k - 4) = 0)
    (hA : r (k - 3) = 5 ∨ r (k - 3) = 14)
    (hB : r (k - 2) = 5 ∨ r (k - 2) = 14)
    (hX : r (k - 1) = 0 ∨
      (r (k - 2) = 14 ∧ r (k - 1) = 9)) :
    (q (k - 3) = 2 ∧ 12 ≤ q (k - 2)) ∨
      (r (k - 3) = 14 ∧ r (k - 2) = 14 ∧ r (k - 1) = 0) := by
  have bm4 : k - 4 < 2 * k := by omega
  have bm3 : k - 3 < 2 * k := by omega
  have bm2 : k - 2 < 2 * k := by omega
  have bm1 : k - 1 < 2 * k := by omega
  have b0 : k < 2 * k := by omega
  have bp1 : k + 1 < 2 * k := by omega
  have bp2 : k + 2 < 2 * k := by omega
  have bp3 : k + 3 ≤ 2 * k := by omega
  have im4 : k - 4 + 1 = k - 3 := by omega
  have im3 : k - 3 + 1 = k - 2 := by omega
  have im2 : k - 2 + 1 = k - 1 := by omega
  have im1 : k - 1 + 1 = k := by omega
  have ip2 : k + 2 + 1 = k + 3 := by omega
  have rk0 : 2 * k - 1 - k = k - 1 := by omega
  have rkp1 : 2 * k - 1 - (k + 1) = k - 2 := by omega
  have rkp2 : 2 * k - 1 - (k + 2) = k - 3 := by omega
  have rkm4 : 2 * k - 1 - (k - 4) = k + 3 := by omega
  have rkm3 : 2 * k - 1 - (k - 3) = k + 2 := by omega
  have rkm2 : 2 * k - 1 - (k - 2) = k + 1 := by omega
  have rkm1 : 2 * k - 1 - (k - 1) = k := by omega
  let u := q (k - 3)
  let v := q (k - 2)
  let w := q (k - 1)
  have hu : u ≤ 18 := hq.2.2.1 (k - 3) bm3
  have hv : v ≤ 18 := hq.2.2.1 (k - 2) bm2
  have hw : w ≤ 18 := hq.2.2.1 (k - 1) bm1
  have qk : q k = w := by
    have h := hq.2.2.2.1 k b0
    simpa only [rk0] using h
  have qk1 : q (k + 1) = v := by
    have h := hq.2.2.2.1 (k + 1) bp1
    simpa only [rkp1] using h
  have qk2 : q (k + 2) = u := by
    have h := hq.2.2.2.1 (k + 2) bp2
    simpa only [rkp2] using h
  have cstart : DecimalDigits.carry q (k - 3) = 0 := by
    have hb := carry_bounded q (2 * k) hq.2.2.1 (k - 4) (Nat.le_of_lt bm4)
    have h : DecimalDigits.carry q ((k - 4) + 1) = 0 := by
      change (q (k - 4) + DecimalDigits.carry q (k - 4)) / 10 = 0
      rw [hqzero]
      omega
    simpa only [im4] using h
  have cend : DecimalDigits.carry q (k + 3) = 0 := by
    have he := folded_emission_no_overflow q (2 * k) (k - 4)
      bm4 hq.2.2.2.1 hcq
    rw [hnext (k - 4) bm4,hrzero,hqzero,
      rkm4] at he
    have hl := carry_bounded q (2 * k) hq.2.2.1 (k - 4) (Nat.le_of_lt bm4)
    have hh := carry_bounded q (2 * k) hq.2.2.1 (k + 3) bp3
    omega
  let l₁ := DecimalDigits.carry q (k - 2)
  let l₂ := DecimalDigits.carry q (k - 1)
  let c := DecimalDigits.carry q k
  let h₂ := DecimalDigits.carry q (k + 1)
  let h₁ := DecimalDigits.carry q (k + 2)
  have hl₁ : l₁ ≤ 1 := carry_bounded q (2 * k) hq.2.2.1 (k - 2) (Nat.le_of_lt bm2)
  have hl₂ : l₂ ≤ 1 := carry_bounded q (2 * k) hq.2.2.1 (k - 1) (Nat.le_of_lt bm1)
  have hc : c ≤ 1 := carry_bounded q (2 * k) hq.2.2.1 k (Nat.le_of_lt b0)
  have hh₂ : h₂ ≤ 1 := carry_bounded q (2 * k) hq.2.2.1 (k + 1) (Nat.le_of_lt bp1)
  have hh₁ : h₁ ≤ 1 := carry_bounded q (2 * k) hq.2.2.1 (k + 2) (Nat.le_of_lt bp2)
  have el₁ : l₁ = u / 10 := by
    have h : DecimalDigits.carry q ((k - 3) + 1) = u / 10 := by
      change (u + DecimalDigits.carry q (k - 3)) / 10 = _
      rw [cstart,Nat.add_zero]
    simpa only [im3] using h
  have el₂ : l₂ = (v + l₁) / 10 := by
    have h : DecimalDigits.carry q ((k - 2) + 1) = (v + l₁) / 10 := rfl
    simpa only [im2] using h
  have ec : c = (w + l₂) / 10 := by
    have h : DecimalDigits.carry q ((k - 1) + 1) = (w + l₂) / 10 := rfl
    simpa only [im1] using h
  have eh₂ : h₂ = (w + c) / 10 := by
    change (q k + c) / 10 = (w + c) / 10
    rw [qk]
  have eh₁ : h₁ = (v + h₂) / 10 := by
    change (q (k + 1) + h₂) / 10 = _
    rw [qk1]
  have eouter : (u + h₁) / 10 = 0 := by
    have h : DecimalDigits.carry q ((k + 2) + 1) = (u + h₁) / 10 := by
      change (q (k + 2) + h₁) / 10 = _
      rw [qk2]
    rw [ip2,cend] at h
    exact h.symm
  have ea : r (k - 3) = u % 10 + (u + h₁) % 10 := by
    have h := folded_emission_no_overflow q (2 * k) (k - 3)
      bm3 hq.2.2.2.1 hcq
    rw [hnext (k - 3) bm3,
      rkm3,cstart,Nat.add_zero] at h
    exact h
  have eb : r (k - 2) = (v + l₁) % 10 + (v + h₂) % 10 := by
    have h := folded_emission_no_overflow q (2 * k) (k - 2)
      bm2 hq.2.2.2.1 hcq
    rw [hnext (k - 2) bm2,
      rkm2] at h
    exact h
  have ex : r (k - 1) = (w + l₂) % 10 + (w + c) % 10 := by
    have h := folded_emission_no_overflow q (2 * k) (k - 1)
      bm1 hq.2.2.2.1 hcq
    rw [hnext (k - 1) bm1,
      rkm1] at h
    exact h
  exact scalar_previous_cases u v w (r (k - 3)) (r (k - 2)) (r (k - 1))
    l₁ l₂ c h₂ h₁ hu hv hw hl₁ hl₂ hc hh₂ hh₁ el₁ el₂ ec eh₂ eh₁
    eouter ea eb ex hA hB hX

#print axioms binary_middle_source_cases
#print axioms previous_middle_source_cases
end Direct196Overflow.AZeroEvenMiddle

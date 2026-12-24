import P196.Foundations.LychrelDigitSums

/-!
The follower-eleven next boundary retains the SAME G/F/E/D rows and carries.
Its existing E follower15 and binary D centre contradict the actual
H-derived middle parameter. The only finite proof ranges over Fin10.
-/
namespace Direct196Overflow.AZeroOddNextElevenMiddle
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

private def centerLowG (u : Nat) : Nat := (u + 7) / 10
private def centerHighG (u : Nat) : Nat :=
  (2 * u + centerLowG u) / 10
def outerHighG (u : Nat) : Nat := (u + 7 + centerHighG u) / 10
def nearF (u : Nat) : Nat := (u + 7) % 10 + (u + 7 + centerHighG u) % 10
def centerF (u : Nat) : Nat := 2 * ((2 * u + centerLowG u) % 10)
private def centerLowF (u : Nat) : Nat := nearF u / 10
private def centerHighF (u : Nat) : Nat :=
  (centerF u + centerLowF u) / 10
private def nearHighF (u : Nat) : Nat :=
  (nearF u + centerHighF u) / 10
private def outerHighF (u : Nat) : Nat := (9 + nearHighF u) / 10
private def previousE (u : Nat) : Nat := 9 + (5 + outerHighF u) % 10
private def nearE (u : Nat) : Nat :=
  nearF u % 10 + (9 + nearHighF u) % 10
private def centerE (u : Nat) : Nat :=
  (centerF u + centerLowF u) % 10 +
    (nearF u + centerHighF u) % 10
private def centerLowE (u : Nat) : Nat := (nearE u + 1) / 10
private def centerD (u : Nat) : Nat :=
  (centerE u + centerLowE u) % 10 +
    (centerE u + (centerE u + centerLowE u) / 10) % 10

private theorem scalar_binary_impossible (u : Nat) (hu : u ≤ 9)
    (hg : outerHighG u = 1) (he : previousE u = 15)
    (hd : centerD u = 0 ∨ centerD u = 11) : False := by
  have checked : ∀ u : Fin 10,
      outerHighG u.val = 1 → previousE u.val = 15 →
      ¬ (centerD u.val = 0 ∨ centerD u.val = 11) := by
    decide +kernel
  exact checked ⟨u,by omega⟩ hg he hd

/-- The high port1 and both image coefficients belong to the SAME odd G. -/
theorem nongrowth_middle_images (g f : Nat → Nat) (k u : Nat)
    (hk : 1 ≤ k) (hg : Admissible (2 * k + 1) g)
    (hcg : DecimalDigits.carry g (2 * k + 1) = 0)
    (hgf : ∀ j, j < 2 * k + 1 → nextColumns g (2 * k + 1) j = f j)
    (hnear : g (k - 1) = u + 7) (hcenter : g k = 2 * u)
    (hlo : DecimalDigits.carry g (k - 1) = 0)
    (hhi : DecimalDigits.carry g (k + 2) = 1) :
    outerHighG u = 1 ∧ f (k - 1) = nearF u ∧ f k = centerF u := by
  have bm1 : k - 1 < 2 * k + 1 := by omega
  have b0 : k < 2 * k + 1 := by omega
  have bp1 : k + 1 < 2 * k + 1 := by omega
  have im1 : k - 1 + 1 = k := by omega
  have sp1 : 2 * k + 1 - 1 - (k + 1) = k - 1 := by omega
  have rm1 : 2 * k + 1 - 1 - (k - 1) = k + 1 := by omega
  have r0 : 2 * k + 1 - 1 - k = k := by omega
  have gkp1 : g (k + 1) = u + 7 := by
    have h := hg.2.2.2.1 (k + 1) bp1
    simpa only [sp1,hnear] using h
  have ck : DecimalDigits.carry g k = centerLowG u := by
    have he : DecimalDigits.carry g ((k - 1) + 1) = centerLowG u := by
      change (g (k - 1) + DecimalDigits.carry g (k - 1)) / 10 = _
      rw [hnear,hlo,Nat.add_zero]
      rfl
    simpa only [im1] using he
  have ck1 : DecimalDigits.carry g (k + 1) = centerHighG u := by
    change (g k + DecimalDigits.carry g k) / 10 = _
    rw [hcenter,ck]
    rfl
  have ck2 : DecimalDigits.carry g (k + 2) = outerHighG u := by
    have he : DecimalDigits.carry g ((k + 1) + 1) = outerHighG u := by
      change (g (k + 1) + DecimalDigits.carry g (k + 1)) / 10 = _
      rw [gkp1,ck1]
      rfl
    simpa only [Nat.add_assoc] using he
  have hn := folded_emission_no_overflow g (2 * k + 1) (k - 1)
    bm1 hg.2.2.2.1 hcg
  rw [hgf (k - 1) bm1,hnear,hlo,rm1,ck1] at hn
  have hm := folded_emission_no_overflow g (2 * k + 1) k b0 hg.2.2.2.1 hcg
  rw [hgf k b0,hcenter,r0,ck] at hm
  exact ⟨ck2.symm.trans hhi,
    (by simpa only [nearF,Nat.add_zero] using hn),
    (by simpa only [centerF,Nat.two_mul] using hm)⟩

private theorem five_carry (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (h5 : q i = 5) :
    DecimalDigits.carry q (i + 1) = 0 := by
  have hb := carry_bounded q L hq.2.2.1 i (Nat.le_of_lt hi)
  change (q i + DecimalDigits.carry q i) / 10 = 0
  rw [h5]
  omega

private theorem overflow_middle_images (q r : Nat → Nat) (k u : Nat)
    (hk : 4 ≤ k) (hq : Admissible (2 * k + 1) q)
    (hcq : DecimalDigits.carry q (2 * k + 1) = 1)
    (hqr : ∀ j, j < 2 * k + 2 → nextColumns q (2 * k + 1) j = r j)
    (hA : q (k - 3) = 5) (hB : q (k - 2) = 9)
    (hn : q (k - 1) = nearF u) (hm : q k = centerF u) :
    r (k - 2) = previousE u ∧ r (k - 1) = nearE u ∧ r k = centerE u := by
  have bm3 : k - 3 < 2 * k + 1 := by omega
  have bm2 : k - 2 < 2 * k + 1 := by omega
  have bm1 : k - 1 < 2 * k + 1 := by omega
  have b0 : k < 2 * k + 1 := by omega
  have bp1 : k + 1 < 2 * k + 1 := by omega
  have bp2 : k + 2 < 2 * k + 1 := by omega
  have bp3 : k + 3 < 2 * k + 1 := by omega
  have em2 : k - 2 < 2 * k + 2 := by omega
  have em1 : k - 1 < 2 * k + 2 := by omega
  have e0 : k < 2 * k + 2 := by omega
  have im3 : k - 3 + 1 = k - 2 := by omega
  have im2 : k - 2 + 1 = k - 1 := by omega
  have im1 : k - 1 + 1 = k := by omega
  have ip2 : k + 2 + 1 = k + 3 := by omega
  have sp1 : 2 * k + 1 - 1 - (k + 1) = k - 1 := by omega
  have sp2 : 2 * k + 1 - 1 - (k + 2) = k - 2 := by omega
  have sp3 : 2 * k + 1 - 1 - (k + 3) = k - 3 := by omega
  have rm2 : 2 * k + 1 - (k - 2) = k + 3 := by omega
  have rm1 : 2 * k + 1 - (k - 1) = k + 2 := by omega
  have r0 : 2 * k + 1 - k = k + 1 := by omega
  have qkp1 : q (k + 1) = nearF u := by
    have hs := hq.2.2.2.1 (k + 1) bp1
    simpa only [sp1,hn] using hs
  have qkp2 : q (k + 2) = 9 := by
    have hs := hq.2.2.2.1 (k + 2) bp2
    simpa only [sp2,hB] using hs
  have qkp3 : q (k + 3) = 5 := by
    have hs := hq.2.2.2.1 (k + 3) bp3
    simpa only [sp3,hA] using hs
  have cqm2 : DecimalDigits.carry q (k - 2) = 0 := by
    simpa only [im3] using five_carry q (2 * k + 1) (k - 3) hq bm3 hA
  have cqm1 : DecimalDigits.carry q (k - 1) = 0 := by
    have he : DecimalDigits.carry q ((k - 2) + 1) = 0 := by
      change (q (k - 2) + DecimalDigits.carry q (k - 2)) / 10 = 0
      rw [hB,cqm2]
    simpa only [im2] using he
  have cq0 : DecimalDigits.carry q k = centerLowF u := by
    have he : DecimalDigits.carry q ((k - 1) + 1) = centerLowF u := by
      change (q (k - 1) + DecimalDigits.carry q (k - 1)) / 10 = _
      rw [hn,cqm1,Nat.add_zero]
      rfl
    simpa only [im1] using he
  have cqp1 : DecimalDigits.carry q (k + 1) = centerHighF u := by
    change (q k + DecimalDigits.carry q k) / 10 = _
    rw [hm,cq0]
    rfl
  have cqp2 : DecimalDigits.carry q (k + 2) = nearHighF u := by
    have he : DecimalDigits.carry q ((k + 1) + 1) = nearHighF u := by
      change (q (k + 1) + DecimalDigits.carry q (k + 1)) / 10 = _
      rw [qkp1,cqp1]
      rfl
    simpa only [Nat.add_assoc] using he
  have cqp3 : DecimalDigits.carry q (k + 3) = outerHighF u := by
    have he : DecimalDigits.carry q ((k + 2) + 1) = outerHighF u := by
      change (q (k + 2) + DecimalDigits.carry q (k + 2)) / 10 = _
      rw [qkp2,cqp2]
      rfl
    simpa only [ip2] using he
  have rfirst : r (k - 2) = previousE u := by
    have he := folded_emission_overflow q (2 * k + 1) (k - 2) bm2 hcq
    rw [hqr (k - 2) em2,rm2] at he
    simpa only [extended,if_pos bp3,output,hB,cqm2,qkp3,cqp3,
      previousE,Nat.add_zero,Nat.reduceMod] using he
  have rnear : r (k - 1) = nearE u := by
    have he := folded_emission_overflow q (2 * k + 1) (k - 1) bm1 hcq
    rw [hqr (k - 1) em1,rm1] at he
    simpa only [extended,if_pos bp2,output,hn,cqm1,qkp2,cqp2,nearE,Nat.add_zero] using he
  have rcenter : r k = centerE u := by
    have he := folded_emission_overflow q (2 * k + 1) k b0 hcq
    rw [hqr k e0,r0] at he
    simpa only [extended,if_pos bp1,output,hm,cq0,qkp1,cqp1,centerE] using he
  exact ⟨rfirst,rnear,rcenter⟩

/-- The retained E follower15 and reflected G port1 rule out the binary D middle. -/
theorem binary_odd_middle_impossible (q r s : Nat → Nat) (k u : Nat)
    (hk : 4 ≤ k) (hu : u ≤ 9)
    (hq : Admissible (2 * k + 1) q)
    (hr : Admissible (2 * k + 2) r)
    (hcq : DecimalDigits.carry q (2 * k + 1) = 1)
    (hcr : DecimalDigits.carry r (2 * k + 2) = 0)
    (hqr : ∀ j, j < 2 * k + 2 → nextColumns q (2 * k + 1) j = r j)
    (hrs : ∀ j, j < 2 * k + 2 → nextColumns r (2 * k + 2) j = s j)
    (hA : q (k - 3) = 5) (hB : q (k - 2) = 9)
    (hn : q (k - 1) = nearF u) (hm : q k = centerF u)
    (hhigh : outerHighG u = 1) (hprev : r (k - 2) = 15)
    (hbinary : s k = 0 ∨ s k = 11) : False := by
  have bm2 : k - 2 < 2 * k + 2 := by omega
  have bm1 : k - 1 < 2 * k + 2 := by omega
  have b0 : k < 2 * k + 2 := by omega
  have im2 : k - 2 + 1 = k - 1 := by omega
  have im1 : k - 1 + 1 = k := by omega
  have r0 : 2 * k + 2 - 1 - k = k + 1 := by omega
  obtain ⟨rfirst,rnear,rcenter⟩ :=
    overflow_middle_images q r k u hk hq hcq hqr hA hB hn hm
  have crnear : DecimalDigits.carry r (k - 1) = 1 := by
    have hb := carry_bounded r (2 * k + 2) hr.2.2.1 (k - 2) (Nat.le_of_lt bm2)
    have he : DecimalDigits.carry r ((k - 2) + 1) = 1 := by
      change (r (k - 2) + DecimalDigits.carry r (k - 2)) / 10 = 1
      rw [hprev]
      omega
    simpa only [im2] using he
  have crcenter : DecimalDigits.carry r k = centerLowE u := by
    have he : DecimalDigits.carry r ((k - 1) + 1) = centerLowE u := by
      change (r (k - 1) + DecimalDigits.carry r (k - 1)) / 10 = _
      rw [rnear,crnear]
      rfl
    simpa only [im1] using he
  have crnext : DecimalDigits.carry r (k + 1) =
      (centerE u + centerLowE u) / 10 := by
    change (r k + DecimalDigits.carry r k) / 10 = _
    rw [rcenter,crcenter]
  have he := folded_emission_no_overflow r (2 * k + 2) k b0 hr.2.2.2.1 hcr
  rw [hrs k b0,r0,rcenter,crcenter,crnext] at he
  have hs : s k = centerD u := by simpa only [centerD] using he
  rw [hs] at hbinary
  exact scalar_binary_impossible u hu hhigh (rfirst.symm.trans hprev) hbinary

#print axioms nongrowth_middle_images
#print axioms binary_odd_middle_impossible
end Direct196Overflow.AZeroOddNextElevenMiddle

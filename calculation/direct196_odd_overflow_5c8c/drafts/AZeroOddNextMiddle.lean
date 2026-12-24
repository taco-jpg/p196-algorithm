import P196.Direct196Overflow.AZeroTailBinaryCenter

/-!
The next odd F boundary uses one physical G -> F -> E -> D history.
The finite arithmetic proof has ten values of one actual central parameter.
No discovery calculation or trajectory is repeated.
-/
namespace Direct196Overflow.AZeroOddNextMiddle
open DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

def nearF (v : Nat) : Nat := v % 10 + (v + (2 * v) / 10) % 10
def centerF (v : Nat) : Nat := 2 * ((2 * v) % 10)
private def centerLowF (v : Nat) : Nat := (nearF v + 1) / 10
private def centerHighF (v : Nat) : Nat :=
  (centerF v + centerLowF v) / 10
private def nearHighF (v : Nat) : Nat :=
  (nearF v + centerHighF v) / 10
private def nearE (v : Nat) : Nat :=
  (nearF v + 1) % 10 + (14 + nearHighF v) % 10
private def centerE (v : Nat) : Nat :=
  (centerF v + centerLowF v) % 10 +
    (nearF v + centerHighF v) % 10
private def centerLowE (v : Nat) : Nat := (nearE v + 1) / 10
private def centerD (v : Nat) : Nat :=
  (centerE v + centerLowE v) % 10 +
    (centerE v + (centerE v + centerLowE v) / 10) % 10

private theorem scalar_binary_even (v : Nat) (hv : v ≤ 9)
    (h : centerD v = 0 ∨ centerD v = 11) :
    v ≤ 4 ∧ nearF v % 2 = 0 ∧ centerF v % 2 = 0 := by
  have checked : ∀ v : Fin 10,
      (centerD v.val = 0 ∨ centerD v.val = 11) →
      v.val ≤ 4 ∧ nearF v.val % 2 = 0 ∧ centerF v.val % 2 = 0 := by
    decide +kernel
  exact checked ⟨v,by omega⟩ h

/-- G has odd physical width, and all displayed carries belong to G. -/
theorem nongrowth_middle_images (g f : Nat → Nat) (k v : Nat)
    (hk : 1 ≤ k) (hg : Admissible (2 * k + 1) g)
    (hcg : DecimalDigits.carry g (2 * k + 1) = 0)
    (hgf : ∀ j, j < 2 * k + 1 → nextColumns g (2 * k + 1) j = f j)
    (hv : v ≤ 9) (hnear : g (k - 1) = v) (hcenter : g k = 2 * v)
    (hlo : DecimalDigits.carry g (k - 1) = 0) :
    f (k - 1) = nearF v ∧ f k = centerF v := by
  have ck : DecimalDigits.carry g k = 0 := by
    have he : DecimalDigits.carry g ((k - 1) + 1) = 0 := by
      change (g (k - 1) + DecimalDigits.carry g (k - 1)) / 10 = 0
      rw [hnear,hlo,Nat.add_zero]
      omega
    simpa only [show k - 1 + 1 = k by omega] using he
  have ck1 : DecimalDigits.carry g (k + 1) = (2 * v) / 10 := by
    change (g k + DecimalDigits.carry g k) / 10 = _
    rw [hcenter,ck,Nat.add_zero]
  have hn := folded_emission_no_overflow g (2 * k + 1) (k - 1)
    (by omega) hg.2.2.2.1 hcg
  rw [hgf (k - 1) (by omega),hnear,hlo,
    show 2 * k + 1 - 1 - (k - 1) = k + 1 by omega,ck1] at hn
  have hm := folded_emission_no_overflow g (2 * k + 1) k
    (by omega) hg.2.2.2.1 hcg
  rw [hgf k (by omega),hcenter,
    show 2 * k + 1 - 1 - k = k by omega,ck] at hm
  constructor
  · simpa only [nearF,Nat.add_zero] using hn
  · simpa only [centerF,Nat.add_zero,Nat.two_mul] using hm

private theorem fourteen_carry (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (h14 : q i = 14) :
    DecimalDigits.carry q (i + 1) = 1 := by
  have hb := carry_bounded q L hq.2.2.1 i (Nat.le_of_lt hi)
  change (q i + DecimalDigits.carry q i) / 10 = 1
  rw [h14]
  omega

private theorem overflow_middle_images (q r : Nat → Nat) (k v : Nat)
    (hk : 4 ≤ k) (hq : Admissible (2 * k + 1) q)
    (hcq : DecimalDigits.carry q (2 * k + 1) = 1)
    (hqr : ∀ j, j < 2 * k + 2 → nextColumns q (2 * k + 1) j = r j)
    (hA : q (k - 3) = 14) (hB : q (k - 2) = 14)
    (hn : q (k - 1) = nearF v) (hm : q k = centerF v) :
    r (k - 2) = 10 ∧ r (k - 1) = nearE v ∧ r k = centerE v := by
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
  have qkp1 : q (k + 1) = nearF v := by
    have hs := hq.2.2.2.1 (k + 1) bp1
    simpa only [sp1,hn] using hs
  have qkp2 : q (k + 2) = 14 := by
    have hs := hq.2.2.2.1 (k + 2) bp2
    simpa only [sp2,hB] using hs
  have qkp3 : q (k + 3) = 14 := by
    have hs := hq.2.2.2.1 (k + 3) bp3
    simpa only [sp3,hA] using hs
  have cqm2 : DecimalDigits.carry q (k - 2) = 1 := by
    simpa only [im3] using fourteen_carry q (2 * k + 1) (k - 3) hq bm3 hA
  have cqm1 : DecimalDigits.carry q (k - 1) = 1 := by
    simpa only [im2] using fourteen_carry q (2 * k + 1) (k - 2) hq bm2 hB
  have cq0 : DecimalDigits.carry q k = centerLowF v := by
    have he : DecimalDigits.carry q ((k - 1) + 1) = centerLowF v := by
      change (q (k - 1) + DecimalDigits.carry q (k - 1)) / 10 = _
      rw [hn,cqm1]
      rfl
    simpa only [im1] using he
  have cqp1 : DecimalDigits.carry q (k + 1) = centerHighF v := by
    change (q k + DecimalDigits.carry q k) / 10 = _
    rw [hm,cq0]
    rfl
  have cqp2 : DecimalDigits.carry q (k + 2) = nearHighF v := by
    have he : DecimalDigits.carry q ((k + 1) + 1) = nearHighF v := by
      change (q (k + 1) + DecimalDigits.carry q (k + 1)) / 10 = _
      rw [qkp1,cqp1]
      rfl
    simpa only [Nat.add_assoc] using he
  have cqp3 : DecimalDigits.carry q (k + 3) = 1 := by
    simpa only [ip2] using fourteen_carry q (2 * k + 1) (k + 2) hq bp2 qkp2
  have rfirst : r (k - 2) = 10 := by
    have he := folded_emission_overflow q (2 * k + 1) (k - 2) bm2 hcq
    rw [hqr (k - 2) em2,rm2] at he
    simpa only [extended,if_pos bp3,output,hB,cqm2,qkp3,cqp3,
      Nat.reduceAdd,Nat.reduceMod] using he
  have rnear : r (k - 1) = nearE v := by
    have he := folded_emission_overflow q (2 * k + 1) (k - 1) bm1 hcq
    rw [hqr (k - 1) em1,rm1] at he
    simpa only [extended,if_pos bp2,output,hn,cqm1,qkp2,cqp2,nearE] using he
  have rcenter : r k = centerE v := by
    have he := folded_emission_overflow q (2 * k + 1) k b0 hcq
    rw [hqr k e0,r0] at he
    simpa only [extended,if_pos bp1,output,hm,cq0,qkp1,cqp1,centerE] using he
  exact ⟨rfirst,rnear,rcenter⟩

/-- A binary D centre makes both previously unclassified F cells even.
The complete F->E and E->D maps and actual terminal carries are retained. -/
theorem binary_odd_middle_even (q r s : Nat → Nat) (k v : Nat)
    (hk : 4 ≤ k) (hv : v ≤ 9)
    (hq : Admissible (2 * k + 1) q)
    (hr : Admissible (2 * k + 2) r)
    (hcq : DecimalDigits.carry q (2 * k + 1) = 1)
    (hcr : DecimalDigits.carry r (2 * k + 2) = 0)
    (hqr : ∀ j, j < 2 * k + 2 → nextColumns q (2 * k + 1) j = r j)
    (hrs : ∀ j, j < 2 * k + 2 → nextColumns r (2 * k + 2) j = s j)
    (hA : q (k - 3) = 14) (hB : q (k - 2) = 14)
    (hn : q (k - 1) = nearF v) (hm : q k = centerF v)
    (hbinary : s k = 0 ∨ s k = 11) :
    v ≤ 4 ∧ q (k - 1) % 2 = 0 ∧ q k % 2 = 0 := by
  have bm2 : k - 2 < 2 * k + 2 := by omega
  have bm1 : k - 1 < 2 * k + 2 := by omega
  have b0 : k < 2 * k + 2 := by omega
  have im2 : k - 2 + 1 = k - 1 := by omega
  have im1 : k - 1 + 1 = k := by omega
  have r0 : 2 * k + 2 - 1 - k = k + 1 := by omega
  obtain ⟨rfirst,rnear,rcenter⟩ :=
    overflow_middle_images q r k v hk hq hcq hqr hA hB hn hm
  have crnear : DecimalDigits.carry r (k - 1) = 1 := by
    have hb := carry_bounded r (2 * k + 2) hr.2.2.1 (k - 2) (Nat.le_of_lt bm2)
    have he : DecimalDigits.carry r ((k - 2) + 1) = 1 := by
      change (r (k - 2) + DecimalDigits.carry r (k - 2)) / 10 = 1
      rw [rfirst]
      omega
    simpa only [im2] using he
  have crcenter : DecimalDigits.carry r k = centerLowE v := by
    have he : DecimalDigits.carry r ((k - 1) + 1) = centerLowE v := by
      change (r (k - 1) + DecimalDigits.carry r (k - 1)) / 10 = _
      rw [rnear,crnear]
      rfl
    simpa only [im1] using he
  have crnext : DecimalDigits.carry r (k + 1) =
      (centerE v + centerLowE v) / 10 := by
    change (r k + DecimalDigits.carry r k) / 10 = _
    rw [rcenter,crcenter]
  have he := folded_emission_no_overflow r (2 * k + 2) k b0 hr.2.2.2.1 hcr
  rw [hrs k b0,r0,rcenter,crcenter,crnext] at he
  have hs : s k = centerD v := by simpa only [centerD] using he
  rw [hs] at hbinary
  obtain ⟨hv4,hnEven,hmEven⟩ := scalar_binary_even v hv hbinary
  exact ⟨hv4,(by simpa only [hn] using hnEven),(by simpa only [hm] using hmEven)⟩

#print axioms nongrowth_middle_images
#print axioms binary_odd_middle_even
end Direct196Overflow.AZeroOddNextMiddle

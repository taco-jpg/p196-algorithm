import P196.Direct196Overflow.AZeroTailBinaryCenter

/-!
The next even second-predecessor boundary for the follower-eleven A case.
All arithmetic uses one complete overflow/nonoverflow history. The last
three half-coefficients are 5,9,x; x is bounded but never independently chosen.
-/
namespace Direct196Overflow.AZeroEvenBoundary
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

private def firstImage (x : Nat) : Nat :=
  9 + (5 + (9 + (x + x / 10) / 10) / 10) % 10
private def nearImage (x : Nat) : Nat :=
  x % 10 + (9 + (x + x / 10) / 10) % 10
private def middleImage (x : Nat) : Nat :=
  2 * ((x + x / 10) % 10)
private def nearCarry (x u : Nat) : Nat := (firstImage x + u) / 10
private def middleCarry (x u : Nat) : Nat := (nearImage x + nearCarry x u) / 10
private def afterCarry (x u : Nat) : Nat := (middleImage x + middleCarry x u) / 10
private def nearOutput (x u : Nat) : Nat :=
  (nearImage x + nearCarry x u) % 10 +
  (nearImage x + afterCarry x u) % 10
private def middleOutput (x u : Nat) : Nat :=
  2 * ((middleImage x + middleCarry x u) % 10)

/-- Only the new bounded middle arithmetic is evaluated by the kernel. -/
private theorem scalar_binary_impossible (x u : Nat) (hx : x ≤ 18) (hu : u ≤ 1) :
    ¬ ((middleOutput x u = 0 ∨ middleOutput x u = 11) ∧
       (nearOutput x u = 0 ∨ nearOutput x u = 11)) := by
  have h : ∀ x : Fin 19, ∀ u : Fin 2,
      ¬ ((middleOutput x.val u.val = 0 ∨ middleOutput x.val u.val = 11) ∧
         (nearOutput x.val u.val = 0 ∨ nearOutput x.val u.val = 11)) := by
    decide +kernel
  exact h ⟨x,by omega⟩ ⟨u,by omega⟩

/-- The same complete 5,9,x middle cannot reach a binary third profile. -/
theorem five_nine_binary_boundary_impossible (q r s : Nat → Nat) (k : Nat)
    (hk : 3 ≤ k)
    (hq : Admissible (2 * k) q)
    (hr : Admissible (2 * k + 1) r)
    (hcq : DecimalDigits.carry q (2 * k) = 1)
    (hcr : DecimalDigits.carry r (2 * k + 1) = 0)
    (hnext : ∀ i, i < 2 * k + 1 → nextColumns q (2 * k) i = r i)
    (hafter : ∀ i, i < 2 * k + 1 → nextColumns r (2 * k + 1) i = s i)
    (hbinary : ∀ i, i < 2 * k + 1 → s i = 0 ∨ s i = 11)
    (h5 : q (k - 3) = 5) (h9 : q (k - 2) = 9) : False := by
  let x := q (k - 1)
  let u := DecimalDigits.carry r (k - 2)
  have hx : x ≤ 18 := hq.2.2.1 (k - 1) (by omega)
  have hu : u ≤ 1 := carry_bounded r (2 * k + 1) hr.2.2.1 (k - 2) (by omega)
  have qk : q k = x := by
    have h := hq.2.2.2.1 k (by omega)
    simpa only [show 2 * k - 1 - k = k - 1 by omega] using h
  have qk1 : q (k + 1) = 9 := by
    have h := hq.2.2.2.1 (k + 1) (by omega)
    simpa only [show 2 * k - 1 - (k + 1) = k - 2 by omega,h9] using h
  have qk2 : q (k + 2) = 5 := by
    have h := hq.2.2.2.1 (k + 2) (by omega)
    simpa only [show 2 * k - 1 - (k + 2) = k - 3 by omega,h5] using h
  have cq2 : DecimalDigits.carry q (k - 2) = 0 := by
    have hb := carry_bounded q (2 * k) hq.2.2.1 (k - 3) (by omega)
    have he : DecimalDigits.carry q ((k - 3) + 1) = 0 := by
      change (q (k - 3) + DecimalDigits.carry q (k - 3)) / 10 = 0
      rw [h5]
      omega
    simpa only [show k - 3 + 1 = k - 2 by omega] using he
  have cq1 : DecimalDigits.carry q (k - 1) = 0 := by
    have he : DecimalDigits.carry q ((k - 2) + 1) = 0 := by
      change (q (k - 2) + DecimalDigits.carry q (k - 2)) / 10 = 0
      rw [h9,cq2]
    simpa only [show k - 2 + 1 = k - 1 by omega] using he
  have cq0 : DecimalDigits.carry q k = x / 10 := by
    have he : DecimalDigits.carry q ((k - 1) + 1) = x / 10 := by
      change (x + DecimalDigits.carry q (k - 1)) / 10 = x / 10
      rw [cq1,Nat.add_zero]
    simpa only [show k - 1 + 1 = k by omega] using he
  have cqa : DecimalDigits.carry q (k + 1) = (x + x / 10) / 10 := by
    change (q k + DecimalDigits.carry q k) / 10 = _
    rw [qk,cq0]
  have cqb : DecimalDigits.carry q (k + 2) =
      (9 + (x + x / 10) / 10) / 10 := by
    have he : DecimalDigits.carry q ((k + 1) + 1) =
        (9 + (x + x / 10) / 10) / 10 := by
      change (q (k + 1) + DecimalDigits.carry q (k + 1)) / 10 = _
      rw [qk1,cqa]
    simpa only [Nat.add_assoc] using he
  have rfirst : r (k - 2) = firstImage x := by
    have he := folded_emission_overflow q (2 * k) (k - 2) (by omega) hcq
    rw [show 2 * k - (k - 2) = k + 2 by omega] at he
    have h := (hnext (k - 2) (by omega)).symm.trans he
    simpa only [extended,if_pos (show k + 2 < 2 * k by omega),output,
      h9,cq2,qk2,cqb,Nat.add_zero,Nat.reduceMod,firstImage] using h
  have rnear : r (k - 1) = nearImage x := by
    have he := folded_emission_overflow q (2 * k) (k - 1) (by omega) hcq
    rw [show 2 * k - (k - 1) = k + 1 by omega] at he
    have h := (hnext (k - 1) (by omega)).symm.trans he
    simpa only [extended,if_pos (show k + 1 < 2 * k by omega),output,
      cq1,qk1,cqa,Nat.add_zero,nearImage,x] using h
  have rmid : r k = middleImage x := by
    have he := folded_emission_overflow q (2 * k) k (by omega) hcq
    rw [show 2 * k - k = k by omega] at he
    have h := (hnext k (by omega)).symm.trans he
    simp only [extended,if_pos (show k < 2 * k by omega),output,
      qk,cq0] at h
    simpa only [middleImage,Nat.two_mul] using h
  have crnear : DecimalDigits.carry r (k - 1) = nearCarry x u := by
    have he : DecimalDigits.carry r ((k - 2) + 1) = nearCarry x u := by
      change (r (k - 2) + u) / 10 = nearCarry x u
      rw [rfirst]
      rfl
    simpa only [show k - 2 + 1 = k - 1 by omega] using he
  have crmid : DecimalDigits.carry r k = middleCarry x u := by
    have he : DecimalDigits.carry r ((k - 1) + 1) = middleCarry x u := by
      change (r (k - 1) + DecimalDigits.carry r (k - 1)) / 10 = _
      rw [rnear,crnear]
      rfl
    simpa only [show k - 1 + 1 = k by omega] using he
  have crafter : DecimalDigits.carry r (k + 1) = afterCarry x u := by
    change (r k + DecimalDigits.carry r k) / 10 = _
    rw [rmid,crmid]
    rfl
  have smid : s k = middleOutput x u := by
    have he := folded_emission_no_overflow r (2 * k + 1) k
      (by omega) hr.2.2.2.1 hcr
    have h := (hafter k (by omega)).symm.trans he
    rw [show 2 * k + 1 - 1 - k = k by omega,rmid,crmid] at h
    simpa only [middleOutput,Nat.two_mul] using h
  have snear : s (k - 1) = nearOutput x u := by
    have he := folded_emission_no_overflow r (2 * k + 1) (k - 1)
      (by omega) hr.2.2.2.1 hcr
    have h := (hafter (k - 1) (by omega)).symm.trans he
    simpa only [show 2 * k + 1 - 1 - (k - 1) = k + 1 by omega,
      rnear,crnear,crafter,nearOutput] using h
  have hmid := hbinary k (by omega)
  have hnear := hbinary (k - 1) (by omega)
  rw [smid] at hmid
  rw [snear] at hnear
  exact scalar_binary_impossible x u hx hu ⟨hmid,hnear⟩

private theorem five_nine_tail_values (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m + 5) = ZeroGapASecond.join [14,14,0] m 0 [5,9]) :
    q (m + 3) = 5 ∧ q (m + 4) = 9 := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [5,9]) hp (m + 3) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [5,9]).getD (m + 3) 0 = 5 := by
      change (List.replicate m 0 ++ [5,9]).getD m 0 = 5
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [5,9]) hp (m + 4) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [5,9]).getD (m + 4) 0 = 9 := by
      change (List.replicate m 0 ++ [5,9]).getD (m + 1) 0 = 9
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he

/-- The already surviving follower-eleven boundary must gain one more
column. Every complete transition and the same second-predecessor row
is preserved; this theorem has no ordinary-seed membership assumption. -/
theorem eleven_follower_binary_width (q r s : Nat → Nat) (L m : Nat)
    (hq : Admissible (L - 1) q) (hr : Admissible L r)
    (hcq : DecimalDigits.carry q (L - 1) = 1)
    (hcr : DecimalDigits.carry r L = 0)
    (hnext : ∀ i, i < L → nextColumns q (L - 1) i = r i)
    (hafter : ∀ i, i < L → nextColumns r L i = s i)
    (hbinary : ∀ i, i < L → s i = 0 ∨ s i = 11)
    (hbase : 2 * m + 13 ≤ L)
    (hp : wordPrefix q (m + 5) ∈ ASecondZeroSurvivors.rowsElevenSurvivors m) :
    2 * m + 14 ≤ L := by
  by_cases hlarge : 2 * m + 14 ≤ L
  · exact hlarge
  · exfalso
    have hL : L = 2 * (m + 6) + 1 := by omega
    have hK : L - 1 = 2 * (m + 6) := by omega
    have hp' : wordPrefix q (m + 5) =
        ZeroGapASecond.join [14,14,0] m 0 [5,9] := by
      rw [(ASecondZeroSurvivors.zero_survivors_explicit m).2] at hp
      simpa only [List.mem_singleton] using hp
    obtain ⟨h5,h9⟩ := five_nine_tail_values q m hp'
    have hqa : Admissible (2 * (m + 6)) q := by simpa only [hK] using hq
    have hra : Admissible (2 * (m + 6) + 1) r := by simpa only [hL] using hr
    have hcqa : DecimalDigits.carry q (2 * (m + 6)) = 1 := by
      simpa only [hK] using hcq
    have hcra : DecimalDigits.carry r (2 * (m + 6) + 1) = 0 := by
      simpa only [hL] using hcr
    have hna : ∀ i, i < 2 * (m + 6) + 1 →
        nextColumns q (2 * (m + 6)) i = r i := by
      simpa only [hK,hL] using hnext
    have hfa : ∀ i, i < 2 * (m + 6) + 1 →
        nextColumns r (2 * (m + 6) + 1) i = s i := by
      simpa only [hL] using hafter
    have hba : ∀ i, i < 2 * (m + 6) + 1 → s i = 0 ∨ s i = 11 := by
      simpa only [hL] using hbinary
    apply five_nine_binary_boundary_impossible q r s (m + 6)
      (by omega) hqa hra hcqa hcra hna hfa hba
    · simpa only [show m + 6 - 3 = m + 3 by omega] using h5
    · simpa only [show m + 6 - 2 = m + 4 by omega] using h9

/-- Actual196 adapter retaining the selected canonical rows and both full
maps as explicit premises. No additional late-clock restriction is needed. -/
theorem actual_eleven_follower_fourteen_width
    (t L m : Nat) (d e f : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (he : Canonical (orbit 196 (t - 1)) e L)
    (hf : Canonical (orbit 196 (t - 2)) f (L - 1))
    (hce : DecimalDigits.carry (columnSum e L) L = 0)
    (hcf : DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1)
    (hcols : ∀ i, i < L →
      nextColumns (columnSum f (L - 1)) (L - 1) i = columnSum e L i)
    (hafter : ∀ i, i < L →
      nextColumns (columnSum e L) L i = columnSum d L i)
    (hrow : wordPrefix (columnSum f (L - 1)) (m + 5) ∈
      ASecondZeroSurvivors.rowsElevenSurvivors m)
    (hbase : 2 * m + 13 ≤ L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    2 * m + 14 ≤ L := by
  have hpalStep : Palindrome (step (value d L)) := by
    rw [hcan.2.2.2]
    exact hpal
  have hbinary : ∀ i, i < L → columnSum d L i = 0 ∨ columnSum d L i = 11 :=
    ((DecimalDigits.step_palindrome_iff_overflow d L hcan.1
      hcan.2.1 hcan.2.2.1 hc).mp hpalStep).2
  exact eleven_follower_binary_width
    (columnSum f (L - 1)) (columnSum e L) (columnSum d L) L m
    (NormalizationBridge.canonical_admissible _ _ _ hf)
    (NormalizationBridge.canonical_admissible _ _ _ he)
    hcf hce hcols hafter hbinary hbase hrow

#print axioms five_nine_binary_boundary_impossible
#print axioms eleven_follower_binary_width
#print axioms actual_eleven_follower_fourteen_width
end Direct196Overflow.AZeroEvenBoundary

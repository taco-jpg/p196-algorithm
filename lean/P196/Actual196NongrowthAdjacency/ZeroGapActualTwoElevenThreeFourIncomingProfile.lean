import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile

/-!
SOURCE_ONLY_NATIVE_PENDING.
Returns the SAME actual196 predecessors with full column joins and actual cuts.
Width at least8 and age at least9 are conclusions, not extra caller premises.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem canonical_step_pair_predecessor
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) :
    ∃ a V, Canonical n a V ∧
      Admissible V (columnSum a V) ∧
      nextWidth (columnSum a V) V = L ∧
      (∀ i, i < L → columnSum d L i =
        nextColumns (columnSum a V) V i) := by
  obtain ⟨a, V, ha⟩ := DecimalDigits.canonical_exists n hn
  have hv : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible n a V ha
  obtain ⟨e, he, hrep⟩ := FoldedDecimal.representation_next
    n a (columnSum a V) V ha (fun _ _ => rfl)
  have hW : nextWidth (columnSum a V) V = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (step n) e (nextWidth (columnSum a V) V) he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hd)
  rw [hW] at he hrep
  have hsame : ∀ i, i < L → columnSum d L i = columnSum e L i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      (step n) (step n) d e L hd he).mp rfl
  have hjoin : ∀ i, i < L → columnSum d L i =
      nextColumns (columnSum a V) V i := by
    intro i hi
    exact (hsame i hi).trans (hrep i hi)
  exact ⟨a, V, ha, hv, hW, hjoin⟩

private theorem target_width_seven
    (d : Nat → Nat) (L : Nat) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 2)
    (h1 : columnSum d L 1 = 11)
    (h2 : columnSum d L 2 = 3)
    (h3 : columnSum d L 3 = 4) : 7 ≤ L := by
  by_cases hseven : 7 ≤ L
  · exact hseven
  · have hcases : L = 4 ∨ L = 5 ∨ L = 6 := by omega
    have hs := columnSum_symmetric d L 3 (by omega)
    rcases hcases with rfl | rfl | rfl
    · change columnSum d 4 3 = columnSum d 4 0 at hs
      omega
    · change columnSum d 5 3 = columnSum d 5 1 at hs
      omega
    · change columnSum d 6 3 = columnSum d 6 2 at hs
      omega

theorem actual196_two_eleven_three_four_incoming_profile
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 2)
    (h1 : columnSum d L 1 = 11)
    (h2 : columnSum d L 2 = 3)
    (h3 : columnSum d L 3 = 4) :
    ∃ (q v : Nat → Nat) (V a b c h : Nat),
      8 ≤ L ∧ 9 ≤ k ∧
      Canonical (orbit 196 (k-1)) q L ∧
      Canonical (orbit 196 (k-2)) v V ∧
      Admissible L (columnSum q L) ∧ Admissible V (columnSum v V) ∧
      V+1 = L ∧
      nextWidth (columnSum q L) L = L ∧
      nextWidth (columnSum v V) V = L ∧
      (∀ i, i < L → nextColumns (columnSum q L) L i = columnSum d L i) ∧
      (∀ i, i < L → nextColumns (columnSum v V) V i = columnSum q L i) ∧
      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q L) V L ∧
      [columnSum q L 0, columnSum q L 1, columnSum q L 2, columnSum q L 3] = [1, 5, 11, 11] ∧
      [carry (columnSum q L) 0, carry (columnSum q L) 1, carry (columnSum q L) 2,
        carry (columnSum q L) 3, carry (columnSum q L) 4] = [0, 0, 0, 1, 1] ∧
      [carry (columnSum q L) L, carry (columnSum q L) (L-1), carry (columnSum q L) (L-2),
        carry (columnSum q L) (L-3), carry (columnSum q L) (L-4)] = [0, 0, 1, 1, 1] ∧
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =
        [10, 4+9*a, 7+9*b, 4+9*c] ∧
      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,
        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧
      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),
        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] := by
  have hL7 := target_width_seven d L hL h0 h1 h2 h3
  obtain ⟨e, W, he, hlower, hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hW : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e W he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical
          (orbit 196 k) d L hd)
  have hk7 : 7 ≤ k := by omega
  have ht1 : orbit (orbit 196 (k-1)) 1 = orbit 196 k := by
    have ht := (LychrelCertificates.orbit_add 196 (k-1) 1).symm
    have hi : k-1+1 = k := by omega
    simpa only [hi] using ht
  have hs1 : step (orbit 196 (k-1)) = orbit 196 k := ht1
  have hd1 : Canonical (step (orbit 196 (k-1))) d L := by
    rw [hs1]
    exact hd
  obtain ⟨q, Q, hqcan, hqAdm, hQL, hdq⟩ :=
    canonical_step_pair_predecessor (orbit 196 (k-1)) d L
      (DecimalDigits.orbit_positive 196 (by decide) (k-1)) hd1
  have ht2 : orbit (orbit 196 (k-2)) 1 = orbit 196 (k-1) := by
    have ht := (LychrelCertificates.orbit_add 196 (k-2) 1).symm
    have hi : k-2+1 = k-1 := by omega
    simpa only [hi] using ht
  have hs2 : step (orbit 196 (k-2)) = orbit 196 (k-1) := ht2
  have hq1can : Canonical (step (orbit 196 (k-2))) q Q := by
    rw [hs2]
    exact hqcan
  obtain ⟨v, V, hvcan, hvAdm, hvQ, hqv⟩ :=
    canonical_step_pair_predecessor (orbit 196 (k-2)) q Q
      (DecimalDigits.orbit_positive 196 (by decide) (k-2)) hq1can
  have hnextW : 4 ≤ nextWidth (columnSum q Q) Q := by
    rw [hQL]
    exact hL
  obtain ⟨hclock, hq2, hq3, hql3, hql4, hqr3, hqr4,
    a, b, c, h, ha, hb, hc, hh, hvp, hvl, hvr⟩ :=
    two_incoming_two_eleven_three_four_profile
      (columnSum v V) (columnSum q Q) V Q hvAdm hqAdm hvQ
      (fun i hi => (hqv i hi).symm) hnextW
      ((hdq 0 (by omega)).symm.trans h0)
      ((hdq 1 (by omega)).symm.trans h1)
      ((hdq 2 (by omega)).symm.trans h2)
      ((hdq 3 (by omega)).symm.trans h3)
  have hcuts := hclock
  obtain ⟨hV4, hQ5, hVQ, hvG, hqNG, hq0, hq1,
    hql1, hql2, hqr1, hqr2, hv0, hvl1, hvc⟩ := hcuts
  have hQeq : Q = L := by
    simpa only [nextWidth, if_pos hqNG] using hQL
  have hLQ : L = Q := hQeq.symm
  subst hLQ
  have hv2 : columnSum v V 2 = 7+9*b := by
    exact congrArg (fun xs : List Nat => xs.getD 2 0) hvp
  have hv3 : columnSum v V 3 = 4+9*c := by
    exact congrArg (fun xs : List Nat => xs.getD 3 0) hvp
  have hL8 : 8 ≤ L := by
    by_cases hgood : 8 ≤ L
    · exact hgood
    · have hLeq : L = 7 := by omega
      have hVeq : V = 6 := by omega
      have hs := columnSum_symmetric v V 3 (by omega)
      have hi : V-1-3 = 2 := by omega
      rw [hi] at hs
      omega
  have hk9 : 9 ≤ k := by omega
  have hql0 : carry (columnSum q L) 0 = 0 := rfl
  refine ⟨q, v, V, a, b, c, h, hL8, hk9,
    hqcan, hvcan, hqAdm, hvAdm, hVQ, hQL, hvQ,
    ?_, ?_, hclock, ?_, ?_, ?_,
    ha, hb, hc, hh, hvp, hvl, hvr⟩
  · intro i hi
    exact (hdq i hi).symm
  · intro i hi
    exact (hqv i hi).symm
  · simp only [hq0, hq1, hq2, hq3]
  · simp only [hql0, hql1, hql2, hql3, hql4]
  · simp only [hqNG, hqr1, hqr2, hqr3, hqr4]

#print axioms actual196_two_eleven_three_four_incoming_profile

end P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile

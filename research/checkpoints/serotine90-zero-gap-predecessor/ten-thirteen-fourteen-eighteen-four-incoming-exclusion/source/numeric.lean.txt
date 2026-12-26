import P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion

/-!
SOURCE_ONLY_NATIVE_PENDING.
Four genuine canonical incoming edges exclude the paired prefix10/13/14/18.
The supplied target digit function and width are preserved. Target symmetry
derives width at least seven; the actual196 width bound supplies age at least
seven, so the actual endpoint has no caller-age or ancestor premise.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion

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
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 13)
    (h2 : columnSum d L 2 = 14)
    (h3 : columnSum d L 3 = 18) : 7 ≤ L := by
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

private theorem next_width_upper (q : Nat → Nat) (W : Nat) :
    nextWidth q W ≤ W+1 := by
  unfold nextWidth
  split <;> omega

theorem four_reverse_add_ten_thirteen_fourteen_eighteen_impossible
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 13)
    (h2 : columnSum d L 2 = 14)
    (h3 : columnSum d L 3 = 18) : False := by
  have hL7 := target_width_seven d L hL h0 h1 h2 h3
  obtain ⟨a, A, ha, haAdm, hAL, hda⟩ :=
    canonical_step_pair_predecessor (orbit n 3) d L
      (DecimalDigits.orbit_positive n hn 3) hd
  obtain ⟨b, B, hb, hbAdm, hBA, hab⟩ :=
    canonical_step_pair_predecessor (orbit n 2) a A
      (DecimalDigits.orbit_positive n hn 2) ha
  obtain ⟨c, C, hc, hcAdm, hCB, hbc⟩ :=
    canonical_step_pair_predecessor (orbit n 1) b B
      (DecimalDigits.orbit_positive n hn 1) hb
  obtain ⟨v, V, hv, hvAdm, hVC, hcv⟩ :=
    canonical_step_pair_predecessor n c C hn hc
  have hA6 : 6 ≤ A := by
    have hmax := next_width_upper (columnSum a A) A
    omega
  obtain ⟨hAg, hA0, hA1, hA2, hA3, _, _, _, _, _, _, _, _⟩ :=
    ten_thirteen_fourteen_eighteen_forces_nongrowing
      (columnSum a A) A haAdm (by omega)
      ((hda 0 (by omega)).symm.trans h0)
      ((hda 1 (by omega)).symm.trans h1)
      ((hda 2 (by omega)).symm.trans h2)
      ((hda 3 (by omega)).symm.trans h3)
  have hAeq : A = L := by
    simpa only [nextWidth, if_pos hAg] using hAL
  have hB6 : 6 ≤ B := by
    have hmax := next_width_upper (columnSum b B) B
    omega
  obtain ⟨hBg, hB0, hB1, hB2, hB3, _, _, _, _, _, _, _, _⟩ :=
    five_six_seventeen_eight_forces_nongrowing
      (columnSum b B) B hbAdm (by omega)
      ((hab 0 (by omega)).symm.trans hA0)
      ((hab 1 (by omega)).symm.trans hA1)
      ((hab 2 (by omega)).symm.trans hA2)
      ((hab 3 (by omega)).symm.trans hA3)
  have hBeq : B = A := by
    simpa only [nextWidth, if_pos hBg] using hBA
  have hC6 : 6 ≤ C := by
    have hmax := next_width_upper (columnSum c C) C
    omega
  obtain ⟨hCg, hC0, hC1, hC2, hC3, _, _, _, _, _, _, _, _⟩ :=
    two_thirteen_eight_four_forces_nongrowing
      (columnSum c C) C hcAdm (by omega)
      ((hbc 0 (by omega)).symm.trans hB0)
      ((hbc 1 (by omega)).symm.trans hB1)
      ((hbc 2 (by omega)).symm.trans hB2)
      ((hbc 3 (by omega)).symm.trans hB3)
  have hCeq : C = B := by
    simpa only [nextWidth, if_pos hCg] using hCB
  have hV6 : 6 ≤ V := by
    have hmax := next_width_upper (columnSum v V) V
    omega
  exact one_six_fourteen_one_incoming_impossible
    (columnSum v V) V hvAdm (by omega)
    ((hcv 0 (by omega)).symm.trans hC0)
    ((hcv 1 (by omega)).symm.trans hC1)
    ((hcv 2 (by omega)).symm.trans hC2)
    ((hcv 3 (by omega)).symm.trans hC3)

theorem actual196_ten_thirteen_fourteen_eighteen_impossible
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 13)
    (h2 : columnSum d L 2 = 14)
    (h3 : columnSum d L 3 = 18) : False := by
  have hL7 := target_width_seven d L hL h0 h1 h2 h3
  obtain ⟨e, W, he, hlower, hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hW : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e W he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical
          (orbit 196 k) d L hd)
  have hk7 : 7 ≤ k := by omega
  have hage : k-4+4 = k := by omega
  have htime : orbit (orbit 196 (k-4)) 4 = orbit 196 k := by
    have h := (LychrelCertificates.orbit_add 196 (k-4) 4).symm
    simpa only [hage] using h
  have hcan : Canonical (orbit (orbit 196 (k-4)) 4) d L := by
    rw [htime]
    exact hd
  exact four_reverse_add_ten_thirteen_fourteen_eighteen_impossible
    (orbit 196 (k-4)) d L
    (DecimalDigits.orbit_positive 196 (by decide) (k-4))
    hcan hL h0 h1 h2 h3

#print axioms four_reverse_add_ten_thirteen_fourteen_eighteen_impossible
#print axioms actual196_ten_thirteen_fourteen_eighteen_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion

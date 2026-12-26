import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth

/-!
SOURCE_ONLY_NATIVE_PENDING.
Two SAME canonical numeric ancestors restrict the fourth paired coefficient
of a supplied2/11/4 target whose width is at least four.
The actual196 attachment requires only age at least two.
Every canonical width and complete finite join is constructed internally.
No occurrence or global orbit claim is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth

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


theorem two_reverse_add_two_eleven_four_fourth_cases
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 2) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 2)
    (h1 : columnSum d L 1 = 11)
    (h2 : columnSum d L 2 = 4) :
    columnSum d L 3 = 9 ∨ columnSum d L 3 = 15 ∨
      columnSum d L 3 = 16 ∨ columnSum d L 3 = 17 ∨
      columnSum d L 3 = 18 := by
  obtain ⟨a, A, ha, haAdm, hAL, hda⟩ :=
    canonical_step_pair_predecessor (orbit n 1) d L
      (DecimalDigits.orbit_positive n hn 1) hd
  obtain ⟨b, B, hb, hbAdm, hBA, hab⟩ :=
    canonical_step_pair_predecessor n a A hn ha
  have hba : ∀ i, i < A → nextColumns (columnSum b B) B i = columnSum a A i :=
    fun i hi => (hab i hi).symm
  have hcases := two_incoming_two_eleven_four_fourth_cases
    (columnSum b B) (columnSum a A) B A hbAdm haAdm hBA hba (by omega)
    ((hda 0 (by omega)).symm.trans h0)
    ((hda 1 (by omega)).symm.trans h1)
    ((hda 2 (by omega)).symm.trans h2)
  have hfourth : columnSum d L 3 = nextColumns (columnSum a A) A 3 :=
    hda 3 (by omega)
  simpa only [← hfourth] using hcases

theorem actual196_two_eleven_four_fourth_cases
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 2 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 2)
    (h1 : columnSum d L 1 = 11)
    (h2 : columnSum d L 2 = 4) :
    columnSum d L 3 = 9 ∨ columnSum d L 3 = 15 ∨
      columnSum d L 3 = 16 ∨ columnSum d L 3 = 17 ∨
      columnSum d L 3 = 18 := by
  have hage : k-2+2 = k := by omega
  have htime : orbit (orbit 196 (k-2)) 2 = orbit 196 k := by
    have h := (LychrelCertificates.orbit_add 196 (k-2) 2).symm
    simpa only [hage] using h
  have hcan : Canonical (orbit (orbit 196 (k-2)) 2) d L := by
    rw [htime]
    exact hd
  exact two_reverse_add_two_eleven_four_fourth_cases
    (orbit 196 (k-2)) d L
    (DecimalDigits.orbit_positive 196 (by decide) (k-2))
    hcan hL h0 h1 h2

#print axioms two_reverse_add_two_eleven_four_fourth_cases
#print axioms actual196_two_eleven_four_fourth_cases

end P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenFourIncomingFourth

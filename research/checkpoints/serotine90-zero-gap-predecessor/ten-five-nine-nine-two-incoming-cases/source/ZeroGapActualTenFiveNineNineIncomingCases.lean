import P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases

/-!
SOURCE_ONLY_NATIVE_PENDING.
Two SAME canonical numeric ancestors of a supplied10/5/9/9 target.
The actual196 attachment explicitly requires age at least two.
Every width and complete finite join is retained. No occurrence is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def CanonicalTwoIncoming (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
  ∃ a A b B,
    Canonical (orbit n 1) a A ∧ Canonical n b B ∧
    Admissible A (columnSum a A) ∧ Admissible B (columnSum b B) ∧
    nextWidth (columnSum a A) A = L ∧
    (∀ i, i < L → columnSum d L i = nextColumns (columnSum a A) A i) ∧
    nextWidth (columnSum b B) B = A ∧
    (∀ i, i < A → nextColumns (columnSum b B) B i = columnSum a A i) ∧
    TwoIncomingCases (columnSum b B) (columnSum a A) B A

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


theorem two_reverse_add_ten_five_nine_nine_cases
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 2) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9) :
    CanonicalTwoIncoming n d L := by
  obtain ⟨a, A, ha, haAdm, hAL, hda⟩ :=
    canonical_step_pair_predecessor (orbit n 1) d L
      (DecimalDigits.orbit_positive n hn 1) hd
  obtain ⟨b, B, hb, hbAdm, hBA, hab⟩ :=
    canonical_step_pair_predecessor n a A hn ha
  have hba : ∀ i, i < A → nextColumns (columnSum b B) B i = columnSum a A i :=
    fun i hi => (hab i hi).symm
  have hcases := two_incoming_ten_five_nine_nine_cases
    (columnSum b B) (columnSum a A) B A hbAdm haAdm hBA hba (by omega)
    ((hda 0 (by omega)).symm.trans h0)
    ((hda 1 (by omega)).symm.trans h1)
    ((hda 2 (by omega)).symm.trans h2)
    ((hda 3 (by omega)).symm.trans h3)
  exact ⟨a, A, b, B, ha, hb, haAdm, hbAdm, hAL, hda, hBA, hba, hcases⟩

theorem actual196_ten_five_nine_nine_cases
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 2 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9) :
    CanonicalTwoIncoming (orbit 196 (k-2)) d L := by
  have hage : k-2+2 = k := by omega
  have htime : orbit (orbit 196 (k-2)) 2 = orbit 196 k := by
    have h := (LychrelCertificates.orbit_add 196 (k-2) 2).symm
    simpa only [hage] using h
  have hcan : Canonical (orbit (orbit 196 (k-2)) 2) d L := by
    rw [htime]
    exact hd
  exact two_reverse_add_ten_five_nine_nine_cases
    (orbit 196 (k-2)) d L
    (DecimalDigits.orbit_positive 196 (by decide) (k-2))
    hcan hL h0 h1 h2 h3

#print axioms two_reverse_add_ten_five_nine_nine_cases
#print axioms actual196_ten_five_nine_nine_cases

end P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineIncomingCases

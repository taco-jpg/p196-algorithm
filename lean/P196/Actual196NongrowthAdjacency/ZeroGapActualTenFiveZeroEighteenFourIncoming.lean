import P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroEighteenFourIncoming

/-!
SOURCE_ONLY_NATIVE_PENDING.

A SAME-canonical four-step numeric attachment of the10/5/0/18 exclusion.
The caller's target digit function and width are retained. Every ancestor
comes from its actual positive numeric state, and every full finite join
uses the Foundation canonical normalization and pair-column uniqueness APIs.

The actual196 endpoint states its four-step age requirement explicitly.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroEighteenFourIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The canonical transport helper is retained byte-exact from the
previous source-reviewed four-step bridge. Its original Foundation
proof supplies the full SAME-target pair-column equality. -/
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


theorem four_reverse_add_ten_five_zero_eighteen_impossible
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 0)
    (h3 : columnSum d L 3 = 18) : False := by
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
  have hba : ∀ i, i < A → nextColumns (columnSum b B) B i = columnSum a A i :=
    fun i hi => (hab i hi).symm
  have hcb : ∀ i, i < B → nextColumns (columnSum c C) C i = columnSum b B i :=
    fun i hi => (hbc i hi).symm
  have hvc : ∀ i, i < C → nextColumns (columnSum v V) V i = columnSum c C i :=
    fun i hi => (hcv i hi).symm
  exact four_incoming_ten_five_zero_eighteen_impossible
    (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)
    V C B A hvAdm hcAdm hbAdm haAdm hVC hvc hCB hcb hBA hba
    (by omega)
    ((hda 0 (by omega)).symm.trans h0)
    ((hda 1 (by omega)).symm.trans h1)
    ((hda 2 (by omega)).symm.trans h2)
    ((hda 3 (by omega)).symm.trans h3)

theorem actual196_ten_five_zero_eighteen_impossible
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 0)
    (h3 : columnSum d L 3 = 18) : False := by
  have hage : k-4+4 = k := by omega
  have htime : orbit (orbit 196 (k-4)) 4 = orbit 196 k := by
    have h := (LychrelCertificates.orbit_add 196 (k-4) 4).symm
    simpa only [hage] using h
  have hcan : Canonical (orbit (orbit 196 (k-4)) 4) d L := by
    rw [htime]
    exact hd
  exact four_reverse_add_ten_five_zero_eighteen_impossible
    (orbit 196 (k-4)) d L
    (DecimalDigits.orbit_positive 196 (by decide) (k-4))
    hcan hL h0 h1 h2 h3

#print axioms four_reverse_add_ten_five_zero_eighteen_impossible
#print axioms actual196_ten_five_zero_eighteen_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming

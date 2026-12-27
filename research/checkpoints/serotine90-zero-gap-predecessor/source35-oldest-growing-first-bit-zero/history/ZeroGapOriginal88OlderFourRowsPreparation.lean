import P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestGrowingSevenProfile

/-!
SOURCE_PREPARATION_ONLY_UNCOMPILED.
This complete private proof prepares four physical canonical predecessors
of the SAME retained s at t-25, with derived widths21,20,19,18.
It contains no public first-bit exclusion and no placeholder proof.
The separate four-edge obstruction belongs to Strip; its final public
interface will be applied in a distinct completed actual consumer.
This preparation file is outside all canonical/native selections.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OlderFourRowsPreparation

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

private theorem canonical_four_older_rows
    (t S : Nat) (s : Nat → Nat)
    (hLate : 110 ≤ t) (hS : 22 ≤ S)
    (hs : Canonical (orbit 196 (t-25)) s S) :
    ∃ (s1 : Nat → Nat) (S1 : Nat) (s2 : Nat → Nat) (S2 : Nat)
      (s3 : Nat → Nat) (S3 : Nat) (s4 : Nat → Nat) (S4 : Nat),
      Canonical (orbit 196 (t-26)) s1 S1 ∧
      Admissible S1 (columnSum s1 S1) ∧
      nextWidth (columnSum s1 S1) S1 = S ∧
      (∀ j, j < S → nextColumns (columnSum s1 S1) S1 j = columnSum s S j) ∧
      21 ≤ S1 ∧
      Canonical (orbit 196 (t-27)) s2 S2 ∧
      Admissible S2 (columnSum s2 S2) ∧
      nextWidth (columnSum s2 S2) S2 = S1 ∧
      (∀ j, j < S1 → nextColumns (columnSum s2 S2) S2 j = columnSum s1 S1 j) ∧
      20 ≤ S2 ∧
      Canonical (orbit 196 (t-28)) s3 S3 ∧
      Admissible S3 (columnSum s3 S3) ∧
      nextWidth (columnSum s3 S3) S3 = S2 ∧
      (∀ j, j < S2 → nextColumns (columnSum s3 S3) S3 j = columnSum s2 S2 j) ∧
      19 ≤ S3 ∧
      Canonical (orbit 196 (t-29)) s4 S4 ∧
      Admissible S4 (columnSum s4 S4) ∧
      nextWidth (columnSum s4 S4) S4 = S3 ∧
      (∀ j, j < S3 → nextColumns (columnSum s4 S4) S4 j = columnSum s3 S3 j) ∧
      18 ≤ S4 := by
  have hTime1 : (t-26)+1 = t-25 := by omega
  have hStep1 : step (orbit 196 (t-26)) = orbit 196 (t-25) := by
    have h := (LychrelCertificates.orbit_add 196 (t-26) 1).symm
    simpa only [hTime1] using h
  have hNext1 : Canonical (step (orbit 196 (t-26))) s S := by
    rw [hStep1]
    exact hs
  obtain ⟨s1,S1,hs1Can,hs1Adm,hs1Width,hs1Back⟩ :=
    canonical_step_pair_predecessor (orbit 196 (t-26)) s S
      (DecimalDigits.orbit_positive 196 (by decide) (t-26)) hNext1
  have hs1Join : ∀ j, j < S →
      nextColumns (columnSum s1 S1) S1 j = columnSum s S j := by
    intro j hj
    exact (hs1Back j hj).symm
  have hS1Large : 21 ≤ S1 := by
    have hWidth := hs1Width
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hTime2 : (t-27)+1 = t-26 := by omega
  have hStep2 : step (orbit 196 (t-27)) = orbit 196 (t-26) := by
    have h := (LychrelCertificates.orbit_add 196 (t-27) 1).symm
    simpa only [hTime2] using h
  have hNext2 : Canonical (step (orbit 196 (t-27))) s1 S1 := by
    rw [hStep2]
    exact hs1Can
  obtain ⟨s2,S2,hs2Can,hs2Adm,hs2Width,hs2Back⟩ :=
    canonical_step_pair_predecessor (orbit 196 (t-27)) s1 S1
      (DecimalDigits.orbit_positive 196 (by decide) (t-27)) hNext2
  have hs2Join : ∀ j, j < S1 →
      nextColumns (columnSum s2 S2) S2 j = columnSum s1 S1 j := by
    intro j hj
    exact (hs2Back j hj).symm
  have hS2Large : 20 ≤ S2 := by
    have hWidth := hs2Width
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hTime3 : (t-28)+1 = t-27 := by omega
  have hStep3 : step (orbit 196 (t-28)) = orbit 196 (t-27) := by
    have h := (LychrelCertificates.orbit_add 196 (t-28) 1).symm
    simpa only [hTime3] using h
  have hNext3 : Canonical (step (orbit 196 (t-28))) s2 S2 := by
    rw [hStep3]
    exact hs2Can
  obtain ⟨s3,S3,hs3Can,hs3Adm,hs3Width,hs3Back⟩ :=
    canonical_step_pair_predecessor (orbit 196 (t-28)) s2 S2
      (DecimalDigits.orbit_positive 196 (by decide) (t-28)) hNext3
  have hs3Join : ∀ j, j < S2 →
      nextColumns (columnSum s3 S3) S3 j = columnSum s2 S2 j := by
    intro j hj
    exact (hs3Back j hj).symm
  have hS3Large : 19 ≤ S3 := by
    have hWidth := hs3Width
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hTime4 : (t-29)+1 = t-28 := by omega
  have hStep4 : step (orbit 196 (t-29)) = orbit 196 (t-28) := by
    have h := (LychrelCertificates.orbit_add 196 (t-29) 1).symm
    simpa only [hTime4] using h
  have hNext4 : Canonical (step (orbit 196 (t-29))) s3 S3 := by
    rw [hStep4]
    exact hs3Can
  obtain ⟨s4,S4,hs4Can,hs4Adm,hs4Width,hs4Back⟩ :=
    canonical_step_pair_predecessor (orbit 196 (t-29)) s3 S3
      (DecimalDigits.orbit_positive 196 (by decide) (t-29)) hNext4
  have hs4Join : ∀ j, j < S3 →
      nextColumns (columnSum s4 S4) S4 j = columnSum s3 S3 j := by
    intro j hj
    exact (hs4Back j hj).symm
  have hS4Large : 18 ≤ S4 := by
    have hWidth := hs4Width
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  exact ⟨s1,S1,s2,S2,s3,S3,s4,S4,hs1Can,hs1Adm,hs1Width,hs1Join,hS1Large,hs2Can,hs2Adm,hs2Width,hs2Join,hS2Large,hs3Can,hs3Adm,hs3Width,hs3Join,hS3Large,hs4Can,hs4Adm,hs4Width,hs4Join,hS4Large⟩

end P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OlderFourRowsPreparation

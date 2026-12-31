import P196.Boundaries.Seam76.PhysicalBridge.Padding

namespace N76PhysicalBridge.SourceRows

set_option Elab.async false

open Agent120.Neutral MovingWall N76AssemblyMod11 LatticeBand
open N76PhysicalBridge

theorem row_3434 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 20 41) + (1) * (lowAt Q 20 41) + (-10) * (lowAt Q 20 42)) ∧ ((1) * (coefficientAt Q 20 41) + (1) * (lowAt Q 20 41) + (-10) * (lowAt Q 20 42)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 20).J.length = 21 :=
    source_length Q 20 (by decide) (hQ 20 (by decide))
  have hv : (edge Q 20).V.length = 3 := by change (pieces 20).V.length = 3; decide
  have h := source_low_interval Q 20 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 20 41 + lowAt Q 20 41 - 10 * lowAt Q 20 42 ∧ coefficientAt Q 20 41 + lowAt Q 20 41 - 10 * lowAt Q 20 42 ≤ 9 at h
  omega

theorem row_3436 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 21 41) + (-1) * (coefficientAt Q 20 41) + (-1) * (lowAt Q 20 41) + (10) * (lowAt Q 20 42) + (-1) * (coefficientAt Q 20 40) + (-1) * (highAt Q 20 41) + (10) * (highAt Q 20 40)) = (0) := by
  have hlen : (edge Q 20).J.length = 21 :=
    source_length Q 20 (by decide) (hQ 20 (by decide))
  have h := extended_transition Q hQ 20 41 (by decide) (by decide)
    (hE 20 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 21 41 =
    coefficientAt Q 20 41 + lowAt Q 20 41 - 10 * lowAt Q 20 42 +
    coefficientAt Q 20 40 + highAt Q 20 41 - 10 * highAt Q 20 40 at h
  omega

theorem row_3437 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-10) ≤ ((1) * (lowAt Q 20 42) + (-10) * (lowAt Q 20 43)) ∧ ((1) * (lowAt Q 20 42) + (-10) * (lowAt Q 20 43)) ≤ (-1)) := fun _hE => by
  have hlen : (edge Q 20).J.length = 21 :=
    source_length Q 20 (by decide) (hQ 20 (by decide))
  have hv : (edge Q 20).V.length = 3 := by change (pieces 20).V.length = 3; decide
  have h := source_low_interval Q 20 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 20 42 + lowAt Q 20 42 - 10 * lowAt Q 20 43 ∧ coefficientAt Q 20 42 + lowAt Q 20 42 - 10 * lowAt Q 20 43 ≤ 9 at h
  have hc0 : coefficientAt Q 20 42 = 10 :=
    coefficientAt_right Q 20 (by decide) (hQ 20 (by decide)) 42 (by decide)
  simp only [hc0] at h
  omega

theorem row_3438 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-10) ≤ ((1) * (highAt Q 20 43) + (-10) * (highAt Q 20 42)) ∧ ((1) * (highAt Q 20 43) + (-10) * (highAt Q 20 42)) ≤ (-1)) := fun _hE => by
  have hlen : (edge Q 20).J.length = 21 :=
    source_length Q 20 (by decide) (hQ 20 (by decide))
  have hv : (edge Q 20).V.length = 3 := by change (pieces 20).V.length = 3; decide
  have h := source_high_interval Q 20 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 20 42 + highAt Q 20 43 - 10 * highAt Q 20 42 ∧ coefficientAt Q 20 42 + highAt Q 20 43 - 10 * highAt Q 20 42 ≤ 9 at h
  have hc0 : coefficientAt Q 20 42 = 10 :=
    coefficientAt_right Q 20 (by decide) (hQ 20 (by decide)) 42 (by decide)
  simp only [hc0] at h
  omega

theorem row_3439 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 20 42) + (10) * (lowAt Q 20 43) + (-1) * (coefficientAt Q 20 41) + (-1) * (highAt Q 20 42) + (10) * (highAt Q 20 41)) = (5) := by
  have hlen : (edge Q 20).J.length = 21 :=
    source_length Q 20 (by decide) (hQ 20 (by decide))
  have h := extended_transition Q hQ 20 42 (by decide) (by decide)
    (hE 20 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 21 42 =
    coefficientAt Q 20 42 + lowAt Q 20 42 - 10 * lowAt Q 20 43 +
    coefficientAt Q 20 41 + highAt Q 20 42 - 10 * highAt Q 20 41 at h
  have hc0 : coefficientAt Q 21 42 = 5 :=
    coefficientAt_right Q 21 (by decide) (hQ 21 (by decide)) 42 (by decide)
  have hc1 : coefficientAt Q 20 42 = 10 :=
    coefficientAt_right Q 20 (by decide) (hQ 20 (by decide)) 42 (by decide)
  simp only [hc0, hc1] at h
  omega

theorem row_3590 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 21 38) + (1) * (lowAt Q 21 38) + (-10) * (lowAt Q 21 39)) ∧ ((1) * (coefficientAt Q 21 38) + (1) * (lowAt Q 21 38) + (-10) * (lowAt Q 21 39)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 21).J.length = 21 :=
    source_length Q 21 (by decide) (hQ 21 (by decide))
  have hv : (edge Q 21).V.length = 3 := by change (pieces 21).V.length = 3; decide
  have h := source_low_interval Q 21 38 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 21 38 + lowAt Q 21 38 - 10 * lowAt Q 21 39 ∧ coefficientAt Q 21 38 + lowAt Q 21 38 - 10 * lowAt Q 21 39 ≤ 9 at h
  omega

theorem row_3595 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 22 39) + (-2) * (coefficientAt Q 21 39) + (-1) * (lowAt Q 21 39) + (10) * (lowAt Q 21 40) + (-1) * (highAt Q 21 40) + (10) * (highAt Q 21 39)) = (0) := by
  have hlen : (edge Q 21).J.length = 21 :=
    source_length Q 21 (by decide) (hQ 21 (by decide))
  have h := extended_transition Q hQ 21 39 (by decide) (by decide)
    (hE 21 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 22 39 =
    coefficientAt Q 21 39 + lowAt Q 21 39 - 10 * lowAt Q 21 40 +
    coefficientAt Q 21 39 + highAt Q 21 40 - 10 * highAt Q 21 39 at h
  omega

theorem row_3598 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 22 40) + (-2) * (coefficientAt Q 21 40) + (-1) * (lowAt Q 21 40) + (10) * (lowAt Q 21 41) + (-1) * (highAt Q 21 41) + (10) * (highAt Q 21 40)) = (0) := by
  have hlen : (edge Q 21).J.length = 21 :=
    source_length Q 21 (by decide) (hQ 21 (by decide))
  have h := extended_transition Q hQ 21 40 (by decide) (by decide)
    (hE 21 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 22 40 =
    coefficientAt Q 21 40 + lowAt Q 21 40 - 10 * lowAt Q 21 41 +
    coefficientAt Q 21 40 + highAt Q 21 41 - 10 * highAt Q 21 40 at h
  omega

theorem row_3599 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 21 41) + (1) * (lowAt Q 21 41) + (-10) * (lowAt Q 21 42)) ∧ ((1) * (coefficientAt Q 21 41) + (1) * (lowAt Q 21 41) + (-10) * (lowAt Q 21 42)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 21).J.length = 21 :=
    source_length Q 21 (by decide) (hQ 21 (by decide))
  have hv : (edge Q 21).V.length = 3 := by change (pieces 21).V.length = 3; decide
  have h := source_low_interval Q 21 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 21 41 + lowAt Q 21 41 - 10 * lowAt Q 21 42 ∧ coefficientAt Q 21 41 + lowAt Q 21 41 - 10 * lowAt Q 21 42 ≤ 9 at h
  omega

theorem row_3600 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 21 41) + (1) * (highAt Q 21 42) + (-10) * (highAt Q 21 41)) ∧ ((1) * (coefficientAt Q 21 41) + (1) * (highAt Q 21 42) + (-10) * (highAt Q 21 41)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 21).J.length = 21 :=
    source_length Q 21 (by decide) (hQ 21 (by decide))
  have hv : (edge Q 21).V.length = 3 := by change (pieces 21).V.length = 3; decide
  have h := source_high_interval Q 21 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 21 41 + highAt Q 21 42 - 10 * highAt Q 21 41 ∧ coefficientAt Q 21 41 + highAt Q 21 42 - 10 * highAt Q 21 41 ≤ 9 at h
  omega

theorem row_3601 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 22 41) + (-2) * (coefficientAt Q 21 41) + (-1) * (lowAt Q 21 41) + (10) * (lowAt Q 21 42) + (-1) * (highAt Q 21 42) + (10) * (highAt Q 21 41)) = (0) := by
  have hlen : (edge Q 21).J.length = 21 :=
    source_length Q 21 (by decide) (hQ 21 (by decide))
  have h := extended_transition Q hQ 21 41 (by decide) (by decide)
    (hE 21 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 22 41 =
    coefficientAt Q 21 41 + lowAt Q 21 41 - 10 * lowAt Q 21 42 +
    coefficientAt Q 21 41 + highAt Q 21 42 - 10 * highAt Q 21 41 at h
  omega

theorem row_3602 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-5) ≤ ((1) * (lowAt Q 21 42) + (-10) * (lowAt Q 21 43)) ∧ ((1) * (lowAt Q 21 42) + (-10) * (lowAt Q 21 43)) ≤ (4)) := fun _hE => by
  have hlen : (edge Q 21).J.length = 21 :=
    source_length Q 21 (by decide) (hQ 21 (by decide))
  have hv : (edge Q 21).V.length = 3 := by change (pieces 21).V.length = 3; decide
  have h := source_low_interval Q 21 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 21 42 + lowAt Q 21 42 - 10 * lowAt Q 21 43 ∧ coefficientAt Q 21 42 + lowAt Q 21 42 - 10 * lowAt Q 21 43 ≤ 9 at h
  have hc0 : coefficientAt Q 21 42 = 5 :=
    coefficientAt_right Q 21 (by decide) (hQ 21 (by decide)) 42 (by decide)
  simp only [hc0] at h
  omega

theorem row_3603 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-5) ≤ ((1) * (highAt Q 21 43) + (-10) * (highAt Q 21 42)) ∧ ((1) * (highAt Q 21 43) + (-10) * (highAt Q 21 42)) ≤ (4)) := fun _hE => by
  have hlen : (edge Q 21).J.length = 21 :=
    source_length Q 21 (by decide) (hQ 21 (by decide))
  have hv : (edge Q 21).V.length = 3 := by change (pieces 21).V.length = 3; decide
  have h := source_high_interval Q 21 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 21 42 + highAt Q 21 43 - 10 * highAt Q 21 42 ∧ coefficientAt Q 21 42 + highAt Q 21 43 - 10 * highAt Q 21 42 ≤ 9 at h
  have hc0 : coefficientAt Q 21 42 = 5 :=
    coefficientAt_right Q 21 (by decide) (hQ 21 (by decide)) 42 (by decide)
  simp only [hc0] at h
  omega

theorem row_3604 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 21 42) + (10) * (lowAt Q 21 43) + (-1) * (highAt Q 21 43) + (10) * (highAt Q 21 42)) = (0) := by
  have hlen : (edge Q 21).J.length = 21 :=
    source_length Q 21 (by decide) (hQ 21 (by decide))
  have h := extended_transition Q hQ 21 42 (by decide) (by decide)
    (hE 21 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 22 42 =
    coefficientAt Q 21 42 + lowAt Q 21 42 - 10 * lowAt Q 21 43 +
    coefficientAt Q 21 42 + highAt Q 21 43 - 10 * highAt Q 21 42 at h
  have hc0 : coefficientAt Q 22 42 = 10 :=
    coefficientAt_right Q 22 (by decide) (hQ 22 (by decide)) 42 (by decide)
  have hc1 : coefficientAt Q 21 42 = 5 :=
    coefficientAt_right Q 21 (by decide) (hQ 21 (by decide)) 42 (by decide)
  simp only [hc0, hc1] at h
  omega

theorem row_3766 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 22 41) + (1) * (highAt Q 22 42) + (-10) * (highAt Q 22 41)) ∧ ((1) * (coefficientAt Q 22 41) + (1) * (highAt Q 22 42) + (-10) * (highAt Q 22 41)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 22).J.length = 21 :=
    source_length Q 22 (by decide) (hQ 22 (by decide))
  have hv : (edge Q 22).V.length = 3 := by change (pieces 22).V.length = 3; decide
  have h := source_high_interval Q 22 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 22 41 + highAt Q 22 42 - 10 * highAt Q 22 41 ∧ coefficientAt Q 22 41 + highAt Q 22 42 - 10 * highAt Q 22 41 ≤ 9 at h
  omega

theorem row_3768 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-10) ≤ ((1) * (lowAt Q 22 42) + (-10) * (lowAt Q 22 43)) ∧ ((1) * (lowAt Q 22 42) + (-10) * (lowAt Q 22 43)) ≤ (-1)) := fun _hE => by
  have hlen : (edge Q 22).J.length = 21 :=
    source_length Q 22 (by decide) (hQ 22 (by decide))
  have hv : (edge Q 22).V.length = 3 := by change (pieces 22).V.length = 3; decide
  have h := source_low_interval Q 22 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 22 42 + lowAt Q 22 42 - 10 * lowAt Q 22 43 ∧ coefficientAt Q 22 42 + lowAt Q 22 42 - 10 * lowAt Q 22 43 ≤ 9 at h
  have hc0 : coefficientAt Q 22 42 = 10 :=
    coefficientAt_right Q 22 (by decide) (hQ 22 (by decide)) 42 (by decide)
  simp only [hc0] at h
  omega

theorem row_3769 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-10) ≤ ((1) * (highAt Q 22 43) + (-10) * (highAt Q 22 42)) ∧ ((1) * (highAt Q 22 43) + (-10) * (highAt Q 22 42)) ≤ (-1)) := fun _hE => by
  have hlen : (edge Q 22).J.length = 21 :=
    source_length Q 22 (by decide) (hQ 22 (by decide))
  have hv : (edge Q 22).V.length = 3 := by change (pieces 22).V.length = 3; decide
  have h := source_high_interval Q 22 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 22 42 + highAt Q 22 43 - 10 * highAt Q 22 42 ∧ coefficientAt Q 22 42 + highAt Q 22 43 - 10 * highAt Q 22 42 ≤ 9 at h
  have hc0 : coefficientAt Q 22 42 = 10 :=
    coefficientAt_right Q 22 (by decide) (hQ 22 (by decide)) 42 (by decide)
  simp only [hc0] at h
  omega

theorem row_3770 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 23 42) + (-1) * (lowAt Q 22 42) + (10) * (lowAt Q 22 43) + (-1) * (coefficientAt Q 22 41) + (-1) * (highAt Q 22 42) + (10) * (highAt Q 22 41)) = (10) := by
  have hlen : (edge Q 22).J.length = 21 :=
    source_length Q 22 (by decide) (hQ 22 (by decide))
  have h := extended_transition Q hQ 22 42 (by decide) (by decide)
    (hE 22 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 23 42 =
    coefficientAt Q 22 42 + lowAt Q 22 42 - 10 * lowAt Q 22 43 +
    coefficientAt Q 22 41 + highAt Q 22 42 - 10 * highAt Q 22 41 at h
  have hc0 : coefficientAt Q 22 42 = 10 :=
    coefficientAt_right Q 22 (by decide) (hQ 22 (by decide)) 42 (by decide)
  simp only [hc0] at h
  omega

theorem row_3933 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 23 42) + (1) * (lowAt Q 23 42) + (-10) * (lowAt Q 23 43)) ∧ ((1) * (coefficientAt Q 23 42) + (1) * (lowAt Q 23 42) + (-10) * (lowAt Q 23 43)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 23).J.length = 21 :=
    source_length Q 23 (by decide) (hQ 23 (by decide))
  have hv : (edge Q 23).V.length = 3 := by change (pieces 23).V.length = 3; decide
  have h := source_low_interval Q 23 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 23 42 + lowAt Q 23 42 - 10 * lowAt Q 23 43 ∧ coefficientAt Q 23 42 + lowAt Q 23 42 - 10 * lowAt Q 23 43 ≤ 9 at h
  omega

theorem row_3934 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 23 42) + (1) * (highAt Q 23 43) + (-10) * (highAt Q 23 42)) ∧ ((1) * (coefficientAt Q 23 42) + (1) * (highAt Q 23 43) + (-10) * (highAt Q 23 42)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 23).J.length = 21 :=
    source_length Q 23 (by decide) (hQ 23 (by decide))
  have hv : (edge Q 23).V.length = 3 := by change (pieces 23).V.length = 3; decide
  have h := source_high_interval Q 23 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 23 42 + highAt Q 23 43 - 10 * highAt Q 23 42 ∧ coefficientAt Q 23 42 + highAt Q 23 43 - 10 * highAt Q 23 42 ≤ 9 at h
  omega

theorem row_3935 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 24 42) + (-2) * (coefficientAt Q 23 42) + (-1) * (lowAt Q 23 42) + (10) * (lowAt Q 23 43) + (-1) * (highAt Q 23 43) + (10) * (highAt Q 23 42)) = (0) := by
  have hlen : (edge Q 23).J.length = 21 :=
    source_length Q 23 (by decide) (hQ 23 (by decide))
  have h := extended_transition Q hQ 23 42 (by decide) (by decide)
    (hE 23 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 24 42 =
    coefficientAt Q 23 42 + lowAt Q 23 42 - 10 * lowAt Q 23 43 +
    coefficientAt Q 23 42 + highAt Q 23 43 - 10 * highAt Q 23 42 at h
  omega

theorem row_3936 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-5) ≤ ((1) * (lowAt Q 23 43) + (-10) * (lowAt Q 23 44)) ∧ ((1) * (lowAt Q 23 43) + (-10) * (lowAt Q 23 44)) ≤ (4)) := fun _hE => by
  have hlen : (edge Q 23).J.length = 21 :=
    source_length Q 23 (by decide) (hQ 23 (by decide))
  have hv : (edge Q 23).V.length = 3 := by change (pieces 23).V.length = 3; decide
  have h := source_low_interval Q 23 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 23 43 + lowAt Q 23 43 - 10 * lowAt Q 23 44 ∧ coefficientAt Q 23 43 + lowAt Q 23 43 - 10 * lowAt Q 23 44 ≤ 9 at h
  have hc0 : coefficientAt Q 23 43 = 5 :=
    coefficientAt_right Q 23 (by decide) (hQ 23 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_3937 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-5) ≤ ((1) * (highAt Q 23 44) + (-10) * (highAt Q 23 43)) ∧ ((1) * (highAt Q 23 44) + (-10) * (highAt Q 23 43)) ≤ (4)) := fun _hE => by
  have hlen : (edge Q 23).J.length = 21 :=
    source_length Q 23 (by decide) (hQ 23 (by decide))
  have hv : (edge Q 23).V.length = 3 := by change (pieces 23).V.length = 3; decide
  have h := source_high_interval Q 23 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 23 43 + highAt Q 23 44 - 10 * highAt Q 23 43 ∧ coefficientAt Q 23 43 + highAt Q 23 44 - 10 * highAt Q 23 43 ≤ 9 at h
  have hc0 : coefficientAt Q 23 43 = 5 :=
    coefficientAt_right Q 23 (by decide) (hQ 23 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_3938 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 23 43) + (10) * (lowAt Q 23 44) + (-1) * (highAt Q 23 44) + (10) * (highAt Q 23 43)) = (0) := by
  have hlen : (edge Q 23).J.length = 21 :=
    source_length Q 23 (by decide) (hQ 23 (by decide))
  have h := extended_transition Q hQ 23 43 (by decide) (by decide)
    (hE 23 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 24 43 =
    coefficientAt Q 23 43 + lowAt Q 23 43 - 10 * lowAt Q 23 44 +
    coefficientAt Q 23 43 + highAt Q 23 44 - 10 * highAt Q 23 43 at h
  have hc0 : coefficientAt Q 24 43 = 10 :=
    coefficientAt_right Q 24 (by decide) (hQ 24 (by decide)) 43 (by decide)
  have hc1 : coefficientAt Q 23 43 = 5 :=
    coefficientAt_right Q 23 (by decide) (hQ 23 (by decide)) 43 (by decide)
  simp only [hc0, hc1] at h
  omega

theorem row_4099 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 24 42) + (1) * (lowAt Q 24 42) + (-10) * (lowAt Q 24 43)) ∧ ((1) * (coefficientAt Q 24 42) + (1) * (lowAt Q 24 42) + (-10) * (lowAt Q 24 43)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 24).J.length = 21 :=
    source_length Q 24 (by decide) (hQ 24 (by decide))
  have hv : (edge Q 24).V.length = 3 := by change (pieces 24).V.length = 3; decide
  have h := source_low_interval Q 24 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 24 42 + lowAt Q 24 42 - 10 * lowAt Q 24 43 ∧ coefficientAt Q 24 42 + lowAt Q 24 42 - 10 * lowAt Q 24 43 ≤ 9 at h
  omega

theorem row_4101 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 25 42) + (-1) * (coefficientAt Q 24 42) + (-1) * (lowAt Q 24 42) + (10) * (lowAt Q 24 43) + (-1) * (coefficientAt Q 24 41) + (-1) * (highAt Q 24 42) + (10) * (highAt Q 24 41)) = (0) := by
  have hlen : (edge Q 24).J.length = 21 :=
    source_length Q 24 (by decide) (hQ 24 (by decide))
  have h := extended_transition Q hQ 24 42 (by decide) (by decide)
    (hE 24 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 25 42 =
    coefficientAt Q 24 42 + lowAt Q 24 42 - 10 * lowAt Q 24 43 +
    coefficientAt Q 24 41 + highAt Q 24 42 - 10 * highAt Q 24 41 at h
  omega

theorem row_4102 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-10) ≤ ((1) * (lowAt Q 24 43) + (-10) * (lowAt Q 24 44)) ∧ ((1) * (lowAt Q 24 43) + (-10) * (lowAt Q 24 44)) ≤ (-1)) := fun _hE => by
  have hlen : (edge Q 24).J.length = 21 :=
    source_length Q 24 (by decide) (hQ 24 (by decide))
  have hv : (edge Q 24).V.length = 3 := by change (pieces 24).V.length = 3; decide
  have h := source_low_interval Q 24 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 24 43 + lowAt Q 24 43 - 10 * lowAt Q 24 44 ∧ coefficientAt Q 24 43 + lowAt Q 24 43 - 10 * lowAt Q 24 44 ≤ 9 at h
  have hc0 : coefficientAt Q 24 43 = 10 :=
    coefficientAt_right Q 24 (by decide) (hQ 24 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_4103 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-10) ≤ ((1) * (highAt Q 24 44) + (-10) * (highAt Q 24 43)) ∧ ((1) * (highAt Q 24 44) + (-10) * (highAt Q 24 43)) ≤ (-1)) := fun _hE => by
  have hlen : (edge Q 24).J.length = 21 :=
    source_length Q 24 (by decide) (hQ 24 (by decide))
  have hv : (edge Q 24).V.length = 3 := by change (pieces 24).V.length = 3; decide
  have h := source_high_interval Q 24 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 24 43 + highAt Q 24 44 - 10 * highAt Q 24 43 ∧ coefficientAt Q 24 43 + highAt Q 24 44 - 10 * highAt Q 24 43 ≤ 9 at h
  have hc0 : coefficientAt Q 24 43 = 10 :=
    coefficientAt_right Q 24 (by decide) (hQ 24 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_4104 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 24 43) + (10) * (lowAt Q 24 44) + (-1) * (coefficientAt Q 24 42) + (-1) * (highAt Q 24 43) + (10) * (highAt Q 24 42)) = (5) := by
  have hlen : (edge Q 24).J.length = 21 :=
    source_length Q 24 (by decide) (hQ 24 (by decide))
  have h := extended_transition Q hQ 24 43 (by decide) (by decide)
    (hE 24 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 25 43 =
    coefficientAt Q 24 43 + lowAt Q 24 43 - 10 * lowAt Q 24 44 +
    coefficientAt Q 24 42 + highAt Q 24 43 - 10 * highAt Q 24 42 at h
  have hc0 : coefficientAt Q 25 43 = 5 :=
    coefficientAt_right Q 25 (by decide) (hQ 25 (by decide)) 43 (by decide)
  have hc1 : coefficientAt Q 24 43 = 10 :=
    coefficientAt_right Q 24 (by decide) (hQ 24 (by decide)) 43 (by decide)
  simp only [hc0, hc1] at h
  omega

theorem row_4255 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 25 39) + (1) * (lowAt Q 25 39) + (-10) * (lowAt Q 25 40)) ∧ ((1) * (coefficientAt Q 25 39) + (1) * (lowAt Q 25 39) + (-10) * (lowAt Q 25 40)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 25).J.length = 21 :=
    source_length Q 25 (by decide) (hQ 25 (by decide))
  have hv : (edge Q 25).V.length = 3 := by change (pieces 25).V.length = 3; decide
  have h := source_low_interval Q 25 39 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 25 39 + lowAt Q 25 39 - 10 * lowAt Q 25 40 ∧ coefficientAt Q 25 39 + lowAt Q 25 39 - 10 * lowAt Q 25 40 ≤ 9 at h
  omega

theorem row_4260 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 26 40) + (-2) * (coefficientAt Q 25 40) + (-1) * (lowAt Q 25 40) + (10) * (lowAt Q 25 41) + (-1) * (highAt Q 25 41) + (10) * (highAt Q 25 40)) = (0) := by
  have hlen : (edge Q 25).J.length = 21 :=
    source_length Q 25 (by decide) (hQ 25 (by decide))
  have h := extended_transition Q hQ 25 40 (by decide) (by decide)
    (hE 25 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 26 40 =
    coefficientAt Q 25 40 + lowAt Q 25 40 - 10 * lowAt Q 25 41 +
    coefficientAt Q 25 40 + highAt Q 25 41 - 10 * highAt Q 25 40 at h
  omega

theorem row_4261 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 25 41) + (1) * (lowAt Q 25 41) + (-10) * (lowAt Q 25 42)) ∧ ((1) * (coefficientAt Q 25 41) + (1) * (lowAt Q 25 41) + (-10) * (lowAt Q 25 42)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 25).J.length = 21 :=
    source_length Q 25 (by decide) (hQ 25 (by decide))
  have hv : (edge Q 25).V.length = 3 := by change (pieces 25).V.length = 3; decide
  have h := source_low_interval Q 25 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 25 41 + lowAt Q 25 41 - 10 * lowAt Q 25 42 ∧ coefficientAt Q 25 41 + lowAt Q 25 41 - 10 * lowAt Q 25 42 ≤ 9 at h
  omega

theorem row_4262 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 25 41) + (1) * (highAt Q 25 42) + (-10) * (highAt Q 25 41)) ∧ ((1) * (coefficientAt Q 25 41) + (1) * (highAt Q 25 42) + (-10) * (highAt Q 25 41)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 25).J.length = 21 :=
    source_length Q 25 (by decide) (hQ 25 (by decide))
  have hv : (edge Q 25).V.length = 3 := by change (pieces 25).V.length = 3; decide
  have h := source_high_interval Q 25 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 25 41 + highAt Q 25 42 - 10 * highAt Q 25 41 ∧ coefficientAt Q 25 41 + highAt Q 25 42 - 10 * highAt Q 25 41 ≤ 9 at h
  omega

theorem row_4263 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 26 41) + (-2) * (coefficientAt Q 25 41) + (-1) * (lowAt Q 25 41) + (10) * (lowAt Q 25 42) + (-1) * (highAt Q 25 42) + (10) * (highAt Q 25 41)) = (0) := by
  have hlen : (edge Q 25).J.length = 21 :=
    source_length Q 25 (by decide) (hQ 25 (by decide))
  have h := extended_transition Q hQ 25 41 (by decide) (by decide)
    (hE 25 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 26 41 =
    coefficientAt Q 25 41 + lowAt Q 25 41 - 10 * lowAt Q 25 42 +
    coefficientAt Q 25 41 + highAt Q 25 42 - 10 * highAt Q 25 41 at h
  omega

theorem row_4264 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 25 42) + (1) * (lowAt Q 25 42) + (-10) * (lowAt Q 25 43)) ∧ ((1) * (coefficientAt Q 25 42) + (1) * (lowAt Q 25 42) + (-10) * (lowAt Q 25 43)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 25).J.length = 21 :=
    source_length Q 25 (by decide) (hQ 25 (by decide))
  have hv : (edge Q 25).V.length = 3 := by change (pieces 25).V.length = 3; decide
  have h := source_low_interval Q 25 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 25 42 + lowAt Q 25 42 - 10 * lowAt Q 25 43 ∧ coefficientAt Q 25 42 + lowAt Q 25 42 - 10 * lowAt Q 25 43 ≤ 9 at h
  omega

theorem row_4265 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 25 42) + (1) * (highAt Q 25 43) + (-10) * (highAt Q 25 42)) ∧ ((1) * (coefficientAt Q 25 42) + (1) * (highAt Q 25 43) + (-10) * (highAt Q 25 42)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 25).J.length = 21 :=
    source_length Q 25 (by decide) (hQ 25 (by decide))
  have hv : (edge Q 25).V.length = 3 := by change (pieces 25).V.length = 3; decide
  have h := source_high_interval Q 25 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 25 42 + highAt Q 25 43 - 10 * highAt Q 25 42 ∧ coefficientAt Q 25 42 + highAt Q 25 43 - 10 * highAt Q 25 42 ≤ 9 at h
  omega

theorem row_4266 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 26 42) + (-2) * (coefficientAt Q 25 42) + (-1) * (lowAt Q 25 42) + (10) * (lowAt Q 25 43) + (-1) * (highAt Q 25 43) + (10) * (highAt Q 25 42)) = (0) := by
  have hlen : (edge Q 25).J.length = 21 :=
    source_length Q 25 (by decide) (hQ 25 (by decide))
  have h := extended_transition Q hQ 25 42 (by decide) (by decide)
    (hE 25 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 26 42 =
    coefficientAt Q 25 42 + lowAt Q 25 42 - 10 * lowAt Q 25 43 +
    coefficientAt Q 25 42 + highAt Q 25 43 - 10 * highAt Q 25 42 at h
  omega

theorem row_4267 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-5) ≤ ((1) * (lowAt Q 25 43) + (-10) * (lowAt Q 25 44)) ∧ ((1) * (lowAt Q 25 43) + (-10) * (lowAt Q 25 44)) ≤ (4)) := fun _hE => by
  have hlen : (edge Q 25).J.length = 21 :=
    source_length Q 25 (by decide) (hQ 25 (by decide))
  have hv : (edge Q 25).V.length = 3 := by change (pieces 25).V.length = 3; decide
  have h := source_low_interval Q 25 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 25 43 + lowAt Q 25 43 - 10 * lowAt Q 25 44 ∧ coefficientAt Q 25 43 + lowAt Q 25 43 - 10 * lowAt Q 25 44 ≤ 9 at h
  have hc0 : coefficientAt Q 25 43 = 5 :=
    coefficientAt_right Q 25 (by decide) (hQ 25 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_4268 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-5) ≤ ((1) * (highAt Q 25 44) + (-10) * (highAt Q 25 43)) ∧ ((1) * (highAt Q 25 44) + (-10) * (highAt Q 25 43)) ≤ (4)) := fun _hE => by
  have hlen : (edge Q 25).J.length = 21 :=
    source_length Q 25 (by decide) (hQ 25 (by decide))
  have hv : (edge Q 25).V.length = 3 := by change (pieces 25).V.length = 3; decide
  have h := source_high_interval Q 25 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 25 43 + highAt Q 25 44 - 10 * highAt Q 25 43 ∧ coefficientAt Q 25 43 + highAt Q 25 44 - 10 * highAt Q 25 43 ≤ 9 at h
  have hc0 : coefficientAt Q 25 43 = 5 :=
    coefficientAt_right Q 25 (by decide) (hQ 25 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_4269 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 25 43) + (10) * (lowAt Q 25 44) + (-1) * (highAt Q 25 44) + (10) * (highAt Q 25 43)) = (0) := by
  have hlen : (edge Q 25).J.length = 21 :=
    source_length Q 25 (by decide) (hQ 25 (by decide))
  have h := extended_transition Q hQ 25 43 (by decide) (by decide)
    (hE 25 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 26 43 =
    coefficientAt Q 25 43 + lowAt Q 25 43 - 10 * lowAt Q 25 44 +
    coefficientAt Q 25 43 + highAt Q 25 44 - 10 * highAt Q 25 43 at h
  have hc0 : coefficientAt Q 26 43 = 10 :=
    coefficientAt_right Q 26 (by decide) (hQ 26 (by decide)) 43 (by decide)
  have hc1 : coefficientAt Q 25 43 = 5 :=
    coefficientAt_right Q 25 (by decide) (hQ 25 (by decide)) 43 (by decide)
  simp only [hc0, hc1] at h
  omega

theorem row_4426 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 27 40) + (-1) * (coefficientAt Q 26 40) + (-1) * (lowAt Q 26 40) + (10) * (lowAt Q 26 41) + (-1) * (coefficientAt Q 26 39) + (-1) * (highAt Q 26 40) + (10) * (highAt Q 26 39)) = (0) := by
  have hlen : (edge Q 26).J.length = 21 :=
    source_length Q 26 (by decide) (hQ 26 (by decide))
  have h := extended_transition Q hQ 26 40 (by decide) (by decide)
    (hE 26 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 27 40 =
    coefficientAt Q 26 40 + lowAt Q 26 40 - 10 * lowAt Q 26 41 +
    coefficientAt Q 26 39 + highAt Q 26 40 - 10 * highAt Q 26 39 at h
  omega

theorem row_4427 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 26 41) + (1) * (lowAt Q 26 41) + (-10) * (lowAt Q 26 42)) ∧ ((1) * (coefficientAt Q 26 41) + (1) * (lowAt Q 26 41) + (-10) * (lowAt Q 26 42)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 26).J.length = 21 :=
    source_length Q 26 (by decide) (hQ 26 (by decide))
  have hv : (edge Q 26).V.length = 3 := by change (pieces 26).V.length = 3; decide
  have h := source_low_interval Q 26 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 26 41 + lowAt Q 26 41 - 10 * lowAt Q 26 42 ∧ coefficientAt Q 26 41 + lowAt Q 26 41 - 10 * lowAt Q 26 42 ≤ 9 at h
  omega

theorem row_4429 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 27 41) + (-1) * (coefficientAt Q 26 41) + (-1) * (lowAt Q 26 41) + (10) * (lowAt Q 26 42) + (-1) * (coefficientAt Q 26 40) + (-1) * (highAt Q 26 41) + (10) * (highAt Q 26 40)) = (0) := by
  have hlen : (edge Q 26).J.length = 21 :=
    source_length Q 26 (by decide) (hQ 26 (by decide))
  have h := extended_transition Q hQ 26 41 (by decide) (by decide)
    (hE 26 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 27 41 =
    coefficientAt Q 26 41 + lowAt Q 26 41 - 10 * lowAt Q 26 42 +
    coefficientAt Q 26 40 + highAt Q 26 41 - 10 * highAt Q 26 40 at h
  omega

theorem row_4430 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 26 42) + (1) * (lowAt Q 26 42) + (-10) * (lowAt Q 26 43)) ∧ ((1) * (coefficientAt Q 26 42) + (1) * (lowAt Q 26 42) + (-10) * (lowAt Q 26 43)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 26).J.length = 21 :=
    source_length Q 26 (by decide) (hQ 26 (by decide))
  have hv : (edge Q 26).V.length = 3 := by change (pieces 26).V.length = 3; decide
  have h := source_low_interval Q 26 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 26 42 + lowAt Q 26 42 - 10 * lowAt Q 26 43 ∧ coefficientAt Q 26 42 + lowAt Q 26 42 - 10 * lowAt Q 26 43 ≤ 9 at h
  omega

theorem row_4432 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 27 42) + (-1) * (coefficientAt Q 26 42) + (-1) * (lowAt Q 26 42) + (10) * (lowAt Q 26 43) + (-1) * (coefficientAt Q 26 41) + (-1) * (highAt Q 26 42) + (10) * (highAt Q 26 41)) = (0) := by
  have hlen : (edge Q 26).J.length = 21 :=
    source_length Q 26 (by decide) (hQ 26 (by decide))
  have h := extended_transition Q hQ 26 42 (by decide) (by decide)
    (hE 26 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 27 42 =
    coefficientAt Q 26 42 + lowAt Q 26 42 - 10 * lowAt Q 26 43 +
    coefficientAt Q 26 41 + highAt Q 26 42 - 10 * highAt Q 26 41 at h
  omega

theorem row_4433 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-10) ≤ ((1) * (lowAt Q 26 43) + (-10) * (lowAt Q 26 44)) ∧ ((1) * (lowAt Q 26 43) + (-10) * (lowAt Q 26 44)) ≤ (-1)) := fun _hE => by
  have hlen : (edge Q 26).J.length = 21 :=
    source_length Q 26 (by decide) (hQ 26 (by decide))
  have hv : (edge Q 26).V.length = 3 := by change (pieces 26).V.length = 3; decide
  have h := source_low_interval Q 26 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 26 43 + lowAt Q 26 43 - 10 * lowAt Q 26 44 ∧ coefficientAt Q 26 43 + lowAt Q 26 43 - 10 * lowAt Q 26 44 ≤ 9 at h
  have hc0 : coefficientAt Q 26 43 = 10 :=
    coefficientAt_right Q 26 (by decide) (hQ 26 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_4434 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-10) ≤ ((1) * (highAt Q 26 44) + (-10) * (highAt Q 26 43)) ∧ ((1) * (highAt Q 26 44) + (-10) * (highAt Q 26 43)) ≤ (-1)) := fun _hE => by
  have hlen : (edge Q 26).J.length = 21 :=
    source_length Q 26 (by decide) (hQ 26 (by decide))
  have hv : (edge Q 26).V.length = 3 := by change (pieces 26).V.length = 3; decide
  have h := source_high_interval Q 26 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 26 43 + highAt Q 26 44 - 10 * highAt Q 26 43 ∧ coefficientAt Q 26 43 + highAt Q 26 44 - 10 * highAt Q 26 43 ≤ 9 at h
  have hc0 : coefficientAt Q 26 43 = 10 :=
    coefficientAt_right Q 26 (by decide) (hQ 26 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_4435 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 26 43) + (10) * (lowAt Q 26 44) + (-1) * (coefficientAt Q 26 42) + (-1) * (highAt Q 26 43) + (10) * (highAt Q 26 42)) = (8) := by
  have hlen : (edge Q 26).J.length = 21 :=
    source_length Q 26 (by decide) (hQ 26 (by decide))
  have h := extended_transition Q hQ 26 43 (by decide) (by decide)
    (hE 26 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 27 43 =
    coefficientAt Q 26 43 + lowAt Q 26 43 - 10 * lowAt Q 26 44 +
    coefficientAt Q 26 42 + highAt Q 26 43 - 10 * highAt Q 26 42 at h
  have hc0 : coefficientAt Q 27 43 = 2 :=
    coefficientAt_right Q 27 (by decide) (hQ 27 (by decide)) 43 (by decide)
  have hc1 : coefficientAt Q 26 43 = 10 :=
    coefficientAt_right Q 26 (by decide) (hQ 26 (by decide)) 43 (by decide)
  simp only [hc0, hc1] at h
  omega

theorem row_4586 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 27 39) + (1) * (lowAt Q 27 39) + (-10) * (lowAt Q 27 40)) ∧ ((1) * (coefficientAt Q 27 39) + (1) * (lowAt Q 27 39) + (-10) * (lowAt Q 27 40)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 27).J.length = 21 :=
    source_length Q 27 (by decide) (hQ 27 (by decide))
  have hv : (edge Q 27).V.length = 3 := by change (pieces 27).V.length = 3; decide
  have h := source_low_interval Q 27 39 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 27 39 + lowAt Q 27 39 - 10 * lowAt Q 27 40 ∧ coefficientAt Q 27 39 + lowAt Q 27 39 - 10 * lowAt Q 27 40 ≤ 9 at h
  omega

theorem row_4588 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 28 39) + (-2) * (coefficientAt Q 27 39) + (-1) * (lowAt Q 27 39) + (10) * (lowAt Q 27 40) + (-1) * (highAt Q 27 40) + (10) * (highAt Q 27 39)) = (0) := by
  have hlen : (edge Q 27).J.length = 21 :=
    source_length Q 27 (by decide) (hQ 27 (by decide))
  have h := extended_transition Q hQ 27 39 (by decide) (by decide)
    (hE 27 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 28 39 =
    coefficientAt Q 27 39 + lowAt Q 27 39 - 10 * lowAt Q 27 40 +
    coefficientAt Q 27 39 + highAt Q 27 40 - 10 * highAt Q 27 39 at h
  omega

theorem row_4591 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 28 40) + (-2) * (coefficientAt Q 27 40) + (-1) * (lowAt Q 27 40) + (10) * (lowAt Q 27 41) + (-1) * (highAt Q 27 41) + (10) * (highAt Q 27 40)) = (0) := by
  have hlen : (edge Q 27).J.length = 21 :=
    source_length Q 27 (by decide) (hQ 27 (by decide))
  have h := extended_transition Q hQ 27 40 (by decide) (by decide)
    (hE 27 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 28 40 =
    coefficientAt Q 27 40 + lowAt Q 27 40 - 10 * lowAt Q 27 41 +
    coefficientAt Q 27 40 + highAt Q 27 41 - 10 * highAt Q 27 40 at h
  omega

theorem row_4593 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 27 41) + (1) * (highAt Q 27 42) + (-10) * (highAt Q 27 41)) ∧ ((1) * (coefficientAt Q 27 41) + (1) * (highAt Q 27 42) + (-10) * (highAt Q 27 41)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 27).J.length = 21 :=
    source_length Q 27 (by decide) (hQ 27 (by decide))
  have hv : (edge Q 27).V.length = 3 := by change (pieces 27).V.length = 3; decide
  have h := source_high_interval Q 27 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 27 41 + highAt Q 27 42 - 10 * highAt Q 27 41 ∧ coefficientAt Q 27 41 + highAt Q 27 42 - 10 * highAt Q 27 41 ≤ 9 at h
  omega

theorem row_4594 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 28 41) + (-2) * (coefficientAt Q 27 41) + (-1) * (lowAt Q 27 41) + (10) * (lowAt Q 27 42) + (-1) * (highAt Q 27 42) + (10) * (highAt Q 27 41)) = (0) := by
  have hlen : (edge Q 27).J.length = 21 :=
    source_length Q 27 (by decide) (hQ 27 (by decide))
  have h := extended_transition Q hQ 27 41 (by decide) (by decide)
    (hE 27 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 28 41 =
    coefficientAt Q 27 41 + lowAt Q 27 41 - 10 * lowAt Q 27 42 +
    coefficientAt Q 27 41 + highAt Q 27 42 - 10 * highAt Q 27 41 at h
  omega

theorem row_4595 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 27 42) + (1) * (lowAt Q 27 42) + (-10) * (lowAt Q 27 43)) ∧ ((1) * (coefficientAt Q 27 42) + (1) * (lowAt Q 27 42) + (-10) * (lowAt Q 27 43)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 27).J.length = 21 :=
    source_length Q 27 (by decide) (hQ 27 (by decide))
  have hv : (edge Q 27).V.length = 3 := by change (pieces 27).V.length = 3; decide
  have h := source_low_interval Q 27 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 27 42 + lowAt Q 27 42 - 10 * lowAt Q 27 43 ∧ coefficientAt Q 27 42 + lowAt Q 27 42 - 10 * lowAt Q 27 43 ≤ 9 at h
  omega

theorem row_4596 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 27 42) + (1) * (highAt Q 27 43) + (-10) * (highAt Q 27 42)) ∧ ((1) * (coefficientAt Q 27 42) + (1) * (highAt Q 27 43) + (-10) * (highAt Q 27 42)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 27).J.length = 21 :=
    source_length Q 27 (by decide) (hQ 27 (by decide))
  have hv : (edge Q 27).V.length = 3 := by change (pieces 27).V.length = 3; decide
  have h := source_high_interval Q 27 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 27 42 + highAt Q 27 43 - 10 * highAt Q 27 42 ∧ coefficientAt Q 27 42 + highAt Q 27 43 - 10 * highAt Q 27 42 ≤ 9 at h
  omega

theorem row_4597 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 28 42) + (-2) * (coefficientAt Q 27 42) + (-1) * (lowAt Q 27 42) + (10) * (lowAt Q 27 43) + (-1) * (highAt Q 27 43) + (10) * (highAt Q 27 42)) = (0) := by
  have hlen : (edge Q 27).J.length = 21 :=
    source_length Q 27 (by decide) (hQ 27 (by decide))
  have h := extended_transition Q hQ 27 42 (by decide) (by decide)
    (hE 27 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 28 42 =
    coefficientAt Q 27 42 + lowAt Q 27 42 - 10 * lowAt Q 27 43 +
    coefficientAt Q 27 42 + highAt Q 27 43 - 10 * highAt Q 27 42 at h
  omega

theorem row_4598 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-2) ≤ ((1) * (lowAt Q 27 43) + (-10) * (lowAt Q 27 44)) ∧ ((1) * (lowAt Q 27 43) + (-10) * (lowAt Q 27 44)) ≤ (7)) := fun _hE => by
  have hlen : (edge Q 27).J.length = 21 :=
    source_length Q 27 (by decide) (hQ 27 (by decide))
  have hv : (edge Q 27).V.length = 3 := by change (pieces 27).V.length = 3; decide
  have h := source_low_interval Q 27 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 27 43 + lowAt Q 27 43 - 10 * lowAt Q 27 44 ∧ coefficientAt Q 27 43 + lowAt Q 27 43 - 10 * lowAt Q 27 44 ≤ 9 at h
  have hc0 : coefficientAt Q 27 43 = 2 :=
    coefficientAt_right Q 27 (by decide) (hQ 27 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_4599 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-2) ≤ ((1) * (highAt Q 27 44) + (-10) * (highAt Q 27 43)) ∧ ((1) * (highAt Q 27 44) + (-10) * (highAt Q 27 43)) ≤ (7)) := fun _hE => by
  have hlen : (edge Q 27).J.length = 21 :=
    source_length Q 27 (by decide) (hQ 27 (by decide))
  have hv : (edge Q 27).V.length = 3 := by change (pieces 27).V.length = 3; decide
  have h := source_high_interval Q 27 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 27 43 + highAt Q 27 44 - 10 * highAt Q 27 43 ∧ coefficientAt Q 27 43 + highAt Q 27 44 - 10 * highAt Q 27 43 ≤ 9 at h
  have hc0 : coefficientAt Q 27 43 = 2 :=
    coefficientAt_right Q 27 (by decide) (hQ 27 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_4600 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 27 43) + (10) * (lowAt Q 27 44) + (-1) * (highAt Q 27 44) + (10) * (highAt Q 27 43)) = (0) := by
  have hlen : (edge Q 27).J.length = 21 :=
    source_length Q 27 (by decide) (hQ 27 (by decide))
  have h := extended_transition Q hQ 27 43 (by decide) (by decide)
    (hE 27 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 28 43 =
    coefficientAt Q 27 43 + lowAt Q 27 43 - 10 * lowAt Q 27 44 +
    coefficientAt Q 27 43 + highAt Q 27 44 - 10 * highAt Q 27 43 at h
  have hc0 : coefficientAt Q 28 43 = 4 :=
    coefficientAt_right Q 28 (by decide) (hQ 28 (by decide)) 43 (by decide)
  have hc1 : coefficientAt Q 27 43 = 2 :=
    coefficientAt_right Q 27 (by decide) (hQ 27 (by decide)) 43 (by decide)
  simp only [hc0, hc1] at h
  omega

theorem row_4749 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 28 38) + (1) * (lowAt Q 28 38) + (-10) * (lowAt Q 28 39)) ∧ ((1) * (coefficientAt Q 28 38) + (1) * (lowAt Q 28 38) + (-10) * (lowAt Q 28 39)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have hv : (edge Q 28).V.length = 3 := by change (pieces 28).V.length = 3; decide
  have h := source_low_interval Q 28 38 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 28 38 + lowAt Q 28 38 - 10 * lowAt Q 28 39 ∧ coefficientAt Q 28 38 + lowAt Q 28 38 - 10 * lowAt Q 28 39 ≤ 9 at h
  omega

theorem row_4754 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 29 39) + (-1) * (coefficientAt Q 28 39) + (-1) * (lowAt Q 28 39) + (10) * (lowAt Q 28 40) + (-1) * (coefficientAt Q 28 38) + (-1) * (highAt Q 28 39) + (10) * (highAt Q 28 38)) = (0) := by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have h := extended_transition Q hQ 28 39 (by decide) (by decide)
    (hE 28 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 29 39 =
    coefficientAt Q 28 39 + lowAt Q 28 39 - 10 * lowAt Q 28 40 +
    coefficientAt Q 28 38 + highAt Q 28 39 - 10 * highAt Q 28 38 at h
  omega

theorem row_4757 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 29 40) + (-1) * (coefficientAt Q 28 40) + (-1) * (lowAt Q 28 40) + (10) * (lowAt Q 28 41) + (-1) * (coefficientAt Q 28 39) + (-1) * (highAt Q 28 40) + (10) * (highAt Q 28 39)) = (0) := by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have h := extended_transition Q hQ 28 40 (by decide) (by decide)
    (hE 28 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 29 40 =
    coefficientAt Q 28 40 + lowAt Q 28 40 - 10 * lowAt Q 28 41 +
    coefficientAt Q 28 39 + highAt Q 28 40 - 10 * highAt Q 28 39 at h
  omega

theorem row_4758 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 28 41) + (1) * (lowAt Q 28 41) + (-10) * (lowAt Q 28 42)) ∧ ((1) * (coefficientAt Q 28 41) + (1) * (lowAt Q 28 41) + (-10) * (lowAt Q 28 42)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have hv : (edge Q 28).V.length = 3 := by change (pieces 28).V.length = 3; decide
  have h := source_low_interval Q 28 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 28 41 + lowAt Q 28 41 - 10 * lowAt Q 28 42 ∧ coefficientAt Q 28 41 + lowAt Q 28 41 - 10 * lowAt Q 28 42 ≤ 9 at h
  omega

theorem row_4760 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 29 41) + (-1) * (coefficientAt Q 28 41) + (-1) * (lowAt Q 28 41) + (10) * (lowAt Q 28 42) + (-1) * (coefficientAt Q 28 40) + (-1) * (highAt Q 28 41) + (10) * (highAt Q 28 40)) = (0) := by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have h := extended_transition Q hQ 28 41 (by decide) (by decide)
    (hE 28 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 29 41 =
    coefficientAt Q 28 41 + lowAt Q 28 41 - 10 * lowAt Q 28 42 +
    coefficientAt Q 28 40 + highAt Q 28 41 - 10 * highAt Q 28 40 at h
  omega

theorem row_4761 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 28 42) + (1) * (lowAt Q 28 42) + (-10) * (lowAt Q 28 43)) ∧ ((1) * (coefficientAt Q 28 42) + (1) * (lowAt Q 28 42) + (-10) * (lowAt Q 28 43)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have hv : (edge Q 28).V.length = 3 := by change (pieces 28).V.length = 3; decide
  have h := source_low_interval Q 28 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 28 42 + lowAt Q 28 42 - 10 * lowAt Q 28 43 ∧ coefficientAt Q 28 42 + lowAt Q 28 42 - 10 * lowAt Q 28 43 ≤ 9 at h
  omega

theorem row_4763 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 29 42) + (-1) * (coefficientAt Q 28 42) + (-1) * (lowAt Q 28 42) + (10) * (lowAt Q 28 43) + (-1) * (coefficientAt Q 28 41) + (-1) * (highAt Q 28 42) + (10) * (highAt Q 28 41)) = (0) := by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have h := extended_transition Q hQ 28 42 (by decide) (by decide)
    (hE 28 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 29 42 =
    coefficientAt Q 28 42 + lowAt Q 28 42 - 10 * lowAt Q 28 43 +
    coefficientAt Q 28 41 + highAt Q 28 42 - 10 * highAt Q 28 41 at h
  omega

theorem row_4764 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-4) ≤ ((1) * (lowAt Q 28 43) + (-10) * (lowAt Q 28 44)) ∧ ((1) * (lowAt Q 28 43) + (-10) * (lowAt Q 28 44)) ≤ (5)) := fun _hE => by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have hv : (edge Q 28).V.length = 3 := by change (pieces 28).V.length = 3; decide
  have h := source_low_interval Q 28 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 28 43 + lowAt Q 28 43 - 10 * lowAt Q 28 44 ∧ coefficientAt Q 28 43 + lowAt Q 28 43 - 10 * lowAt Q 28 44 ≤ 9 at h
  have hc0 : coefficientAt Q 28 43 = 4 :=
    coefficientAt_right Q 28 (by decide) (hQ 28 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_4765 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-4) ≤ ((1) * (highAt Q 28 44) + (-10) * (highAt Q 28 43)) ∧ ((1) * (highAt Q 28 44) + (-10) * (highAt Q 28 43)) ≤ (5)) := fun _hE => by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have hv : (edge Q 28).V.length = 3 := by change (pieces 28).V.length = 3; decide
  have h := source_high_interval Q 28 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 28 43 + highAt Q 28 44 - 10 * highAt Q 28 43 ∧ coefficientAt Q 28 43 + highAt Q 28 44 - 10 * highAt Q 28 43 ≤ 9 at h
  have hc0 : coefficientAt Q 28 43 = 4 :=
    coefficientAt_right Q 28 (by decide) (hQ 28 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_4766 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 28 43) + (10) * (lowAt Q 28 44) + (-1) * (coefficientAt Q 28 42) + (-1) * (highAt Q 28 43) + (10) * (highAt Q 28 42)) = (-1) := by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have h := extended_transition Q hQ 28 43 (by decide) (by decide)
    (hE 28 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 29 43 =
    coefficientAt Q 28 43 + lowAt Q 28 43 - 10 * lowAt Q 28 44 +
    coefficientAt Q 28 42 + highAt Q 28 43 - 10 * highAt Q 28 42 at h
  have hc0 : coefficientAt Q 29 43 = 5 :=
    coefficientAt_right Q 29 (by decide) (hQ 29 (by decide)) 43 (by decide)
  have hc1 : coefficientAt Q 28 43 = 4 :=
    coefficientAt_right Q 28 (by decide) (hQ 28 (by decide)) 43 (by decide)
  simp only [hc0, hc1] at h
  omega

theorem row_4920 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 29 40) + (1) * (lowAt Q 29 40) + (-10) * (lowAt Q 29 41)) ∧ ((1) * (coefficientAt Q 29 40) + (1) * (lowAt Q 29 40) + (-10) * (lowAt Q 29 41)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 29).J.length = 21 :=
    source_length Q 29 (by decide) (hQ 29 (by decide))
  have hv : (edge Q 29).V.length = 3 := by change (pieces 29).V.length = 3; decide
  have h := source_low_interval Q 29 40 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 29 40 + lowAt Q 29 40 - 10 * lowAt Q 29 41 ∧ coefficientAt Q 29 40 + lowAt Q 29 40 - 10 * lowAt Q 29 41 ≤ 9 at h
  omega

theorem row_4922 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 30 40) + (-2) * (coefficientAt Q 29 40) + (-1) * (lowAt Q 29 40) + (10) * (lowAt Q 29 41) + (-1) * (highAt Q 29 41) + (10) * (highAt Q 29 40)) = (0) := by
  have hlen : (edge Q 29).J.length = 21 :=
    source_length Q 29 (by decide) (hQ 29 (by decide))
  have h := extended_transition Q hQ 29 40 (by decide) (by decide)
    (hE 29 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 30 40 =
    coefficientAt Q 29 40 + lowAt Q 29 40 - 10 * lowAt Q 29 41 +
    coefficientAt Q 29 40 + highAt Q 29 41 - 10 * highAt Q 29 40 at h
  omega

theorem row_4924 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 29 41) + (1) * (highAt Q 29 42) + (-10) * (highAt Q 29 41)) ∧ ((1) * (coefficientAt Q 29 41) + (1) * (highAt Q 29 42) + (-10) * (highAt Q 29 41)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 29).J.length = 21 :=
    source_length Q 29 (by decide) (hQ 29 (by decide))
  have hv : (edge Q 29).V.length = 3 := by change (pieces 29).V.length = 3; decide
  have h := source_high_interval Q 29 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 29 41 + highAt Q 29 42 - 10 * highAt Q 29 41 ∧ coefficientAt Q 29 41 + highAt Q 29 42 - 10 * highAt Q 29 41 ≤ 9 at h
  omega

theorem row_4925 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 30 41) + (-2) * (coefficientAt Q 29 41) + (-1) * (lowAt Q 29 41) + (10) * (lowAt Q 29 42) + (-1) * (highAt Q 29 42) + (10) * (highAt Q 29 41)) = (0) := by
  have hlen : (edge Q 29).J.length = 21 :=
    source_length Q 29 (by decide) (hQ 29 (by decide))
  have h := extended_transition Q hQ 29 41 (by decide) (by decide)
    (hE 29 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 30 41 =
    coefficientAt Q 29 41 + lowAt Q 29 41 - 10 * lowAt Q 29 42 +
    coefficientAt Q 29 41 + highAt Q 29 42 - 10 * highAt Q 29 41 at h
  omega

theorem row_4926 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 29 42) + (1) * (lowAt Q 29 42) + (-10) * (lowAt Q 29 43)) ∧ ((1) * (coefficientAt Q 29 42) + (1) * (lowAt Q 29 42) + (-10) * (lowAt Q 29 43)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 29).J.length = 21 :=
    source_length Q 29 (by decide) (hQ 29 (by decide))
  have hv : (edge Q 29).V.length = 3 := by change (pieces 29).V.length = 3; decide
  have h := source_low_interval Q 29 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 29 42 + lowAt Q 29 42 - 10 * lowAt Q 29 43 ∧ coefficientAt Q 29 42 + lowAt Q 29 42 - 10 * lowAt Q 29 43 ≤ 9 at h
  omega

theorem row_4927 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 29 42) + (1) * (highAt Q 29 43) + (-10) * (highAt Q 29 42)) ∧ ((1) * (coefficientAt Q 29 42) + (1) * (highAt Q 29 43) + (-10) * (highAt Q 29 42)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 29).J.length = 21 :=
    source_length Q 29 (by decide) (hQ 29 (by decide))
  have hv : (edge Q 29).V.length = 3 := by change (pieces 29).V.length = 3; decide
  have h := source_high_interval Q 29 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 29 42 + highAt Q 29 43 - 10 * highAt Q 29 42 ∧ coefficientAt Q 29 42 + highAt Q 29 43 - 10 * highAt Q 29 42 ≤ 9 at h
  omega

theorem row_4928 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 30 42) + (-2) * (coefficientAt Q 29 42) + (-1) * (lowAt Q 29 42) + (10) * (lowAt Q 29 43) + (-1) * (highAt Q 29 43) + (10) * (highAt Q 29 42)) = (0) := by
  have hlen : (edge Q 29).J.length = 21 :=
    source_length Q 29 (by decide) (hQ 29 (by decide))
  have h := extended_transition Q hQ 29 42 (by decide) (by decide)
    (hE 29 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 30 42 =
    coefficientAt Q 29 42 + lowAt Q 29 42 - 10 * lowAt Q 29 43 +
    coefficientAt Q 29 42 + highAt Q 29 43 - 10 * highAt Q 29 42 at h
  omega

theorem row_4929 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-5) ≤ ((1) * (lowAt Q 29 43) + (-10) * (lowAt Q 29 44)) ∧ ((1) * (lowAt Q 29 43) + (-10) * (lowAt Q 29 44)) ≤ (4)) := fun _hE => by
  have hlen : (edge Q 29).J.length = 21 :=
    source_length Q 29 (by decide) (hQ 29 (by decide))
  have hv : (edge Q 29).V.length = 3 := by change (pieces 29).V.length = 3; decide
  have h := source_low_interval Q 29 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 29 43 + lowAt Q 29 43 - 10 * lowAt Q 29 44 ∧ coefficientAt Q 29 43 + lowAt Q 29 43 - 10 * lowAt Q 29 44 ≤ 9 at h
  have hc0 : coefficientAt Q 29 43 = 5 :=
    coefficientAt_right Q 29 (by decide) (hQ 29 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_4930 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-5) ≤ ((1) * (highAt Q 29 44) + (-10) * (highAt Q 29 43)) ∧ ((1) * (highAt Q 29 44) + (-10) * (highAt Q 29 43)) ≤ (4)) := fun _hE => by
  have hlen : (edge Q 29).J.length = 21 :=
    source_length Q 29 (by decide) (hQ 29 (by decide))
  have hv : (edge Q 29).V.length = 3 := by change (pieces 29).V.length = 3; decide
  have h := source_high_interval Q 29 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 29 43 + highAt Q 29 44 - 10 * highAt Q 29 43 ∧ coefficientAt Q 29 43 + highAt Q 29 44 - 10 * highAt Q 29 43 ≤ 9 at h
  have hc0 : coefficientAt Q 29 43 = 5 :=
    coefficientAt_right Q 29 (by decide) (hQ 29 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_4931 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 29 43) + (10) * (lowAt Q 29 44) + (-1) * (highAt Q 29 44) + (10) * (highAt Q 29 43)) = (0) := by
  have hlen : (edge Q 29).J.length = 21 :=
    source_length Q 29 (by decide) (hQ 29 (by decide))
  have h := extended_transition Q hQ 29 43 (by decide) (by decide)
    (hE 29 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 30 43 =
    coefficientAt Q 29 43 + lowAt Q 29 43 - 10 * lowAt Q 29 44 +
    coefficientAt Q 29 43 + highAt Q 29 44 - 10 * highAt Q 29 43 at h
  have hc0 : coefficientAt Q 30 43 = 10 :=
    coefficientAt_right Q 30 (by decide) (hQ 30 (by decide)) 43 (by decide)
  have hc1 : coefficientAt Q 29 43 = 5 :=
    coefficientAt_right Q 29 (by decide) (hQ 29 (by decide)) 43 (by decide)
  simp only [hc0, hc1] at h
  omega

theorem row_5088 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 31 40) + (-1) * (coefficientAt Q 30 40) + (-1) * (lowAt Q 30 40) + (10) * (lowAt Q 30 41) + (-1) * (coefficientAt Q 30 39) + (-1) * (highAt Q 30 40) + (10) * (highAt Q 30 39)) = (0) := by
  have hlen : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  have h := extended_transition Q hQ 30 40 (by decide) (by decide)
    (hE 30 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 31 40 =
    coefficientAt Q 30 40 + lowAt Q 30 40 - 10 * lowAt Q 30 41 +
    coefficientAt Q 30 39 + highAt Q 30 40 - 10 * highAt Q 30 39 at h
  omega

theorem row_5091 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 31 41) + (-1) * (coefficientAt Q 30 41) + (-1) * (lowAt Q 30 41) + (10) * (lowAt Q 30 42) + (-1) * (coefficientAt Q 30 40) + (-1) * (highAt Q 30 41) + (10) * (highAt Q 30 40)) = (0) := by
  have hlen : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  have h := extended_transition Q hQ 30 41 (by decide) (by decide)
    (hE 30 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 31 41 =
    coefficientAt Q 30 41 + lowAt Q 30 41 - 10 * lowAt Q 30 42 +
    coefficientAt Q 30 40 + highAt Q 30 41 - 10 * highAt Q 30 40 at h
  omega

theorem row_5093 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 30 42) + (1) * (highAt Q 30 43) + (-10) * (highAt Q 30 42)) ∧ ((1) * (coefficientAt Q 30 42) + (1) * (highAt Q 30 43) + (-10) * (highAt Q 30 42)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  have hv : (edge Q 30).V.length = 3 := by change (pieces 30).V.length = 3; decide
  have h := source_high_interval Q 30 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 30 42 + highAt Q 30 43 - 10 * highAt Q 30 42 ∧ coefficientAt Q 30 42 + highAt Q 30 43 - 10 * highAt Q 30 42 ≤ 9 at h
  omega

theorem row_5094 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 31 42) + (-1) * (coefficientAt Q 30 42) + (-1) * (lowAt Q 30 42) + (10) * (lowAt Q 30 43) + (-1) * (coefficientAt Q 30 41) + (-1) * (highAt Q 30 42) + (10) * (highAt Q 30 41)) = (0) := by
  have hlen : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  have h := extended_transition Q hQ 30 42 (by decide) (by decide)
    (hE 30 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 31 42 =
    coefficientAt Q 30 42 + lowAt Q 30 42 - 10 * lowAt Q 30 43 +
    coefficientAt Q 30 41 + highAt Q 30 42 - 10 * highAt Q 30 41 at h
  omega

theorem row_5095 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-10) ≤ ((1) * (lowAt Q 30 43) + (-10) * (lowAt Q 30 44)) ∧ ((1) * (lowAt Q 30 43) + (-10) * (lowAt Q 30 44)) ≤ (-1)) := fun _hE => by
  have hlen : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  have hv : (edge Q 30).V.length = 3 := by change (pieces 30).V.length = 3; decide
  have h := source_low_interval Q 30 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 30 43 + lowAt Q 30 43 - 10 * lowAt Q 30 44 ∧ coefficientAt Q 30 43 + lowAt Q 30 43 - 10 * lowAt Q 30 44 ≤ 9 at h
  have hc0 : coefficientAt Q 30 43 = 10 :=
    coefficientAt_right Q 30 (by decide) (hQ 30 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_5096 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-10) ≤ ((1) * (highAt Q 30 44) + (-10) * (highAt Q 30 43)) ∧ ((1) * (highAt Q 30 44) + (-10) * (highAt Q 30 43)) ≤ (-1)) := fun _hE => by
  have hlen : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  have hv : (edge Q 30).V.length = 3 := by change (pieces 30).V.length = 3; decide
  have h := source_high_interval Q 30 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 30 43 + highAt Q 30 44 - 10 * highAt Q 30 43 ∧ coefficientAt Q 30 43 + highAt Q 30 44 - 10 * highAt Q 30 43 ≤ 9 at h
  have hc0 : coefficientAt Q 30 43 = 10 :=
    coefficientAt_right Q 30 (by decide) (hQ 30 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_5097 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 31 43) + (-1) * (lowAt Q 30 43) + (10) * (lowAt Q 30 44) + (-1) * (coefficientAt Q 30 42) + (-1) * (highAt Q 30 43) + (10) * (highAt Q 30 42)) = (10) := by
  have hlen : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  have h := extended_transition Q hQ 30 43 (by decide) (by decide)
    (hE 30 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 31 43 =
    coefficientAt Q 30 43 + lowAt Q 30 43 - 10 * lowAt Q 30 44 +
    coefficientAt Q 30 42 + highAt Q 30 43 - 10 * highAt Q 30 42 at h
  have hc0 : coefficientAt Q 30 43 = 10 :=
    coefficientAt_right Q 30 (by decide) (hQ 30 (by decide)) 43 (by decide)
  simp only [hc0] at h
  omega

theorem row_5254 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 31 41) + (1) * (lowAt Q 31 41) + (-10) * (lowAt Q 31 42)) ∧ ((1) * (coefficientAt Q 31 41) + (1) * (lowAt Q 31 41) + (-10) * (lowAt Q 31 42)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 31).J.length = 24 :=
    source_length Q 31 (by decide) (hQ 31 (by decide))
  have hv : (edge Q 31).V.length = 3 := by change (pieces 31).V.length = 3; decide
  have h := source_low_interval Q 31 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 31 41 + lowAt Q 31 41 - 10 * lowAt Q 31 42 ∧ coefficientAt Q 31 41 + lowAt Q 31 41 - 10 * lowAt Q 31 42 ≤ 9 at h
  omega

theorem row_5259 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 32 42) + (-2) * (coefficientAt Q 31 42) + (-1) * (lowAt Q 31 42) + (10) * (lowAt Q 31 43) + (-1) * (highAt Q 31 43) + (10) * (highAt Q 31 42)) = (0) := by
  have hlen : (edge Q 31).J.length = 24 :=
    source_length Q 31 (by decide) (hQ 31 (by decide))
  have h := extended_transition Q hQ 31 42 (by decide) (by decide)
    (hE 31 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 32 42 =
    coefficientAt Q 31 42 + lowAt Q 31 42 - 10 * lowAt Q 31 43 +
    coefficientAt Q 31 42 + highAt Q 31 43 - 10 * highAt Q 31 42 at h
  omega

theorem row_5260 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 31 43) + (1) * (lowAt Q 31 43) + (-10) * (lowAt Q 31 44)) ∧ ((1) * (coefficientAt Q 31 43) + (1) * (lowAt Q 31 43) + (-10) * (lowAt Q 31 44)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 31).J.length = 24 :=
    source_length Q 31 (by decide) (hQ 31 (by decide))
  have hv : (edge Q 31).V.length = 3 := by change (pieces 31).V.length = 3; decide
  have h := source_low_interval Q 31 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 31 43 + lowAt Q 31 43 - 10 * lowAt Q 31 44 ∧ coefficientAt Q 31 43 + lowAt Q 31 43 - 10 * lowAt Q 31 44 ≤ 9 at h
  omega

theorem row_5261 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 31 43) + (1) * (highAt Q 31 44) + (-10) * (highAt Q 31 43)) ∧ ((1) * (coefficientAt Q 31 43) + (1) * (highAt Q 31 44) + (-10) * (highAt Q 31 43)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 31).J.length = 24 :=
    source_length Q 31 (by decide) (hQ 31 (by decide))
  have hv : (edge Q 31).V.length = 3 := by change (pieces 31).V.length = 3; decide
  have h := source_high_interval Q 31 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 31 43 + highAt Q 31 44 - 10 * highAt Q 31 43 ∧ coefficientAt Q 31 43 + highAt Q 31 44 - 10 * highAt Q 31 43 ≤ 9 at h
  omega

theorem row_5262 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 32 43) + (-2) * (coefficientAt Q 31 43) + (-1) * (lowAt Q 31 43) + (10) * (lowAt Q 31 44) + (-1) * (highAt Q 31 44) + (10) * (highAt Q 31 43)) = (0) := by
  have hlen : (edge Q 31).J.length = 24 :=
    source_length Q 31 (by decide) (hQ 31 (by decide))
  have h := extended_transition Q hQ 31 43 (by decide) (by decide)
    (hE 31 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 32 43 =
    coefficientAt Q 31 43 + lowAt Q 31 43 - 10 * lowAt Q 31 44 +
    coefficientAt Q 31 43 + highAt Q 31 44 - 10 * highAt Q 31 43 at h
  omega

theorem row_5263 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-2) ≤ ((1) * (lowAt Q 31 44) + (-10) * (lowAt Q 31 45)) ∧ ((1) * (lowAt Q 31 44) + (-10) * (lowAt Q 31 45)) ≤ (7)) := fun _hE => by
  have hlen : (edge Q 31).J.length = 24 :=
    source_length Q 31 (by decide) (hQ 31 (by decide))
  have hv : (edge Q 31).V.length = 3 := by change (pieces 31).V.length = 3; decide
  have h := source_low_interval Q 31 44 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 31 44 + lowAt Q 31 44 - 10 * lowAt Q 31 45 ∧ coefficientAt Q 31 44 + lowAt Q 31 44 - 10 * lowAt Q 31 45 ≤ 9 at h
  have hc0 : coefficientAt Q 31 44 = 2 :=
    coefficientAt_right Q 31 (by decide) (hQ 31 (by decide)) 44 (by decide)
  simp only [hc0] at h
  omega

theorem row_5264 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-2) ≤ ((1) * (highAt Q 31 45) + (-10) * (highAt Q 31 44)) ∧ ((1) * (highAt Q 31 45) + (-10) * (highAt Q 31 44)) ≤ (7)) := fun _hE => by
  have hlen : (edge Q 31).J.length = 24 :=
    source_length Q 31 (by decide) (hQ 31 (by decide))
  have hv : (edge Q 31).V.length = 3 := by change (pieces 31).V.length = 3; decide
  have h := source_high_interval Q 31 44 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 31 44 + highAt Q 31 45 - 10 * highAt Q 31 44 ∧ coefficientAt Q 31 44 + highAt Q 31 45 - 10 * highAt Q 31 44 ≤ 9 at h
  have hc0 : coefficientAt Q 31 44 = 2 :=
    coefficientAt_right Q 31 (by decide) (hQ 31 (by decide)) 44 (by decide)
  simp only [hc0] at h
  omega

theorem row_5265 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 31 44) + (10) * (lowAt Q 31 45) + (-1) * (highAt Q 31 45) + (10) * (highAt Q 31 44)) = (0) := by
  have hlen : (edge Q 31).J.length = 24 :=
    source_length Q 31 (by decide) (hQ 31 (by decide))
  have h := extended_transition Q hQ 31 44 (by decide) (by decide)
    (hE 31 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 32 44 =
    coefficientAt Q 31 44 + lowAt Q 31 44 - 10 * lowAt Q 31 45 +
    coefficientAt Q 31 44 + highAt Q 31 45 - 10 * highAt Q 31 44 at h
  have hc0 : coefficientAt Q 32 44 = 4 :=
    coefficientAt_right Q 32 (by decide) (hQ 32 (by decide)) 44 (by decide)
  have hc1 : coefficientAt Q 31 44 = 2 :=
    coefficientAt_right Q 31 (by decide) (hQ 31 (by decide)) 44 (by decide)
  simp only [hc0, hc1] at h
  omega

theorem row_5426 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 32 43) + (1) * (lowAt Q 32 43) + (-10) * (lowAt Q 32 44)) ∧ ((1) * (coefficientAt Q 32 43) + (1) * (lowAt Q 32 43) + (-10) * (lowAt Q 32 44)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 32).J.length = 24 :=
    source_length Q 32 (by decide) (hQ 32 (by decide))
  have hv : (edge Q 32).V.length = 3 := by change (pieces 32).V.length = 3; decide
  have h := source_low_interval Q 32 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 32 43 + lowAt Q 32 43 - 10 * lowAt Q 32 44 ∧ coefficientAt Q 32 43 + lowAt Q 32 43 - 10 * lowAt Q 32 44 ≤ 9 at h
  omega

theorem row_5428 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 33 43) + (-1) * (coefficientAt Q 32 43) + (-1) * (lowAt Q 32 43) + (10) * (lowAt Q 32 44) + (-1) * (coefficientAt Q 32 42) + (-1) * (highAt Q 32 43) + (10) * (highAt Q 32 42)) = (0) := by
  have hlen : (edge Q 32).J.length = 24 :=
    source_length Q 32 (by decide) (hQ 32 (by decide))
  have h := extended_transition Q hQ 32 43 (by decide) (by decide)
    (hE 32 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 33 43 =
    coefficientAt Q 32 43 + lowAt Q 32 43 - 10 * lowAt Q 32 44 +
    coefficientAt Q 32 42 + highAt Q 32 43 - 10 * highAt Q 32 42 at h
  omega

theorem row_5429 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-4) ≤ ((1) * (lowAt Q 32 44) + (-10) * (lowAt Q 32 45)) ∧ ((1) * (lowAt Q 32 44) + (-10) * (lowAt Q 32 45)) ≤ (5)) := fun _hE => by
  have hlen : (edge Q 32).J.length = 24 :=
    source_length Q 32 (by decide) (hQ 32 (by decide))
  have hv : (edge Q 32).V.length = 3 := by change (pieces 32).V.length = 3; decide
  have h := source_low_interval Q 32 44 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 32 44 + lowAt Q 32 44 - 10 * lowAt Q 32 45 ∧ coefficientAt Q 32 44 + lowAt Q 32 44 - 10 * lowAt Q 32 45 ≤ 9 at h
  have hc0 : coefficientAt Q 32 44 = 4 :=
    coefficientAt_right Q 32 (by decide) (hQ 32 (by decide)) 44 (by decide)
  simp only [hc0] at h
  omega

theorem row_5430 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-4) ≤ ((1) * (highAt Q 32 45) + (-10) * (highAt Q 32 44)) ∧ ((1) * (highAt Q 32 45) + (-10) * (highAt Q 32 44)) ≤ (5)) := fun _hE => by
  have hlen : (edge Q 32).J.length = 24 :=
    source_length Q 32 (by decide) (hQ 32 (by decide))
  have hv : (edge Q 32).V.length = 3 := by change (pieces 32).V.length = 3; decide
  have h := source_high_interval Q 32 44 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 32 44 + highAt Q 32 45 - 10 * highAt Q 32 44 ∧ coefficientAt Q 32 44 + highAt Q 32 45 - 10 * highAt Q 32 44 ≤ 9 at h
  have hc0 : coefficientAt Q 32 44 = 4 :=
    coefficientAt_right Q 32 (by decide) (hQ 32 (by decide)) 44 (by decide)
  simp only [hc0] at h
  omega

theorem row_5431 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 32 44) + (10) * (lowAt Q 32 45) + (-1) * (coefficientAt Q 32 43) + (-1) * (highAt Q 32 44) + (10) * (highAt Q 32 43)) = (-1) := by
  have hlen : (edge Q 32).J.length = 24 :=
    source_length Q 32 (by decide) (hQ 32 (by decide))
  have h := extended_transition Q hQ 32 44 (by decide) (by decide)
    (hE 32 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 33 44 =
    coefficientAt Q 32 44 + lowAt Q 32 44 - 10 * lowAt Q 32 45 +
    coefficientAt Q 32 43 + highAt Q 32 44 - 10 * highAt Q 32 43 at h
  have hc0 : coefficientAt Q 33 44 = 5 :=
    coefficientAt_right Q 33 (by decide) (hQ 33 (by decide)) 44 (by decide)
  have hc1 : coefficientAt Q 32 44 = 4 :=
    coefficientAt_right Q 32 (by decide) (hQ 32 (by decide)) 44 (by decide)
  simp only [hc0, hc1] at h
  omega

theorem row_5591 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 33 43) + (1) * (lowAt Q 33 43) + (-10) * (lowAt Q 33 44)) ∧ ((1) * (coefficientAt Q 33 43) + (1) * (lowAt Q 33 43) + (-10) * (lowAt Q 33 44)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 33).J.length = 24 :=
    source_length Q 33 (by decide) (hQ 33 (by decide))
  have hv : (edge Q 33).V.length = 3 := by change (pieces 33).V.length = 3; decide
  have h := source_low_interval Q 33 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 33 43 + lowAt Q 33 43 - 10 * lowAt Q 33 44 ∧ coefficientAt Q 33 43 + lowAt Q 33 43 - 10 * lowAt Q 33 44 ≤ 9 at h
  omega

theorem row_5592 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 33 43) + (1) * (highAt Q 33 44) + (-10) * (highAt Q 33 43)) ∧ ((1) * (coefficientAt Q 33 43) + (1) * (highAt Q 33 44) + (-10) * (highAt Q 33 43)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 33).J.length = 24 :=
    source_length Q 33 (by decide) (hQ 33 (by decide))
  have hv : (edge Q 33).V.length = 3 := by change (pieces 33).V.length = 3; decide
  have h := source_high_interval Q 33 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 33 43 + highAt Q 33 44 - 10 * highAt Q 33 43 ∧ coefficientAt Q 33 43 + highAt Q 33 44 - 10 * highAt Q 33 43 ≤ 9 at h
  omega

theorem row_5593 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((1) * (coefficientAt Q 34 43) + (-2) * (coefficientAt Q 33 43) + (-1) * (lowAt Q 33 43) + (10) * (lowAt Q 33 44) + (-1) * (highAt Q 33 44) + (10) * (highAt Q 33 43)) = (0) := by
  have hlen : (edge Q 33).J.length = 24 :=
    source_length Q 33 (by decide) (hQ 33 (by decide))
  have h := extended_transition Q hQ 33 43 (by decide) (by decide)
    (hE 33 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 34 43 =
    coefficientAt Q 33 43 + lowAt Q 33 43 - 10 * lowAt Q 33 44 +
    coefficientAt Q 33 43 + highAt Q 33 44 - 10 * highAt Q 33 43 at h
  omega

theorem row_5594 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-5) ≤ ((1) * (lowAt Q 33 44) + (-10) * (lowAt Q 33 45)) ∧ ((1) * (lowAt Q 33 44) + (-10) * (lowAt Q 33 45)) ≤ (4)) := fun _hE => by
  have hlen : (edge Q 33).J.length = 24 :=
    source_length Q 33 (by decide) (hQ 33 (by decide))
  have hv : (edge Q 33).V.length = 3 := by change (pieces 33).V.length = 3; decide
  have h := source_low_interval Q 33 44 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 33 44 + lowAt Q 33 44 - 10 * lowAt Q 33 45 ∧ coefficientAt Q 33 44 + lowAt Q 33 44 - 10 * lowAt Q 33 45 ≤ 9 at h
  have hc0 : coefficientAt Q 33 44 = 5 :=
    coefficientAt_right Q 33 (by decide) (hQ 33 (by decide)) 44 (by decide)
  simp only [hc0] at h
  omega

theorem row_5595 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-5) ≤ ((1) * (highAt Q 33 45) + (-10) * (highAt Q 33 44)) ∧ ((1) * (highAt Q 33 45) + (-10) * (highAt Q 33 44)) ≤ (4)) := fun _hE => by
  have hlen : (edge Q 33).J.length = 24 :=
    source_length Q 33 (by decide) (hQ 33 (by decide))
  have hv : (edge Q 33).V.length = 3 := by change (pieces 33).V.length = 3; decide
  have h := source_high_interval Q 33 44 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 33 44 + highAt Q 33 45 - 10 * highAt Q 33 44 ∧ coefficientAt Q 33 44 + highAt Q 33 45 - 10 * highAt Q 33 44 ≤ 9 at h
  have hc0 : coefficientAt Q 33 44 = 5 :=
    coefficientAt_right Q 33 (by decide) (hQ 33 (by decide)) 44 (by decide)
  simp only [hc0] at h
  omega

theorem row_5596 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 33 44) + (10) * (lowAt Q 33 45) + (-1) * (highAt Q 33 45) + (10) * (highAt Q 33 44)) = (0) := by
  have hlen : (edge Q 33).J.length = 24 :=
    source_length Q 33 (by decide) (hQ 33 (by decide))
  have h := extended_transition Q hQ 33 44 (by decide) (by decide)
    (hE 33 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 34 44 =
    coefficientAt Q 33 44 + lowAt Q 33 44 - 10 * lowAt Q 33 45 +
    coefficientAt Q 33 44 + highAt Q 33 45 - 10 * highAt Q 33 44 at h
  have hc0 : coefficientAt Q 34 44 = 10 :=
    coefficientAt_right Q 34 (by decide) (hQ 34 (by decide)) 44 (by decide)
  have hc1 : coefficientAt Q 33 44 = 5 :=
    coefficientAt_right Q 33 (by decide) (hQ 33 (by decide)) 44 (by decide)
  simp only [hc0, hc1] at h
  omega

theorem row_5757 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((0) ≤ ((1) * (coefficientAt Q 34 43) + (1) * (lowAt Q 34 43) + (-10) * (lowAt Q 34 44)) ∧ ((1) * (coefficientAt Q 34 43) + (1) * (lowAt Q 34 43) + (-10) * (lowAt Q 34 44)) ≤ (9)) := fun _hE => by
  have hlen : (edge Q 34).J.length = 24 :=
    source_length Q 34 (by decide) (hQ 34 (by decide))
  have hv : (edge Q 34).V.length = 3 := by change (pieces 34).V.length = 3; decide
  have h := source_low_interval Q 34 43 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 34 43 + lowAt Q 34 43 - 10 * lowAt Q 34 44 ∧ coefficientAt Q 34 43 + lowAt Q 34 43 - 10 * lowAt Q 34 44 ≤ 9 at h
  omega

theorem row_5760 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-10) ≤ ((1) * (lowAt Q 34 44) + (-10) * (lowAt Q 34 45)) ∧ ((1) * (lowAt Q 34 44) + (-10) * (lowAt Q 34 45)) ≤ (-1)) := fun _hE => by
  have hlen : (edge Q 34).J.length = 24 :=
    source_length Q 34 (by decide) (hQ 34 (by decide))
  have hv : (edge Q 34).V.length = 3 := by change (pieces 34).V.length = 3; decide
  have h := source_low_interval Q 34 44 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 34 44 + lowAt Q 34 44 - 10 * lowAt Q 34 45 ∧ coefficientAt Q 34 44 + lowAt Q 34 44 - 10 * lowAt Q 34 45 ≤ 9 at h
  have hc0 : coefficientAt Q 34 44 = 10 :=
    coefficientAt_right Q 34 (by decide) (hQ 34 (by decide)) 44 (by decide)
  simp only [hc0] at h
  omega

theorem row_5761 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) →
    ((-10) ≤ ((1) * (highAt Q 34 45) + (-10) * (highAt Q 34 44)) ∧ ((1) * (highAt Q 34 45) + (-10) * (highAt Q 34 44)) ≤ (-1)) := fun _hE => by
  have hlen : (edge Q 34).J.length = 24 :=
    source_length Q 34 (by decide) (hQ 34 (by decide))
  have hv : (edge Q 34).V.length = 3 := by change (pieces 34).V.length = 3; decide
  have h := source_high_interval Q 34 44 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 34 44 + highAt Q 34 45 - 10 * highAt Q 34 44 ∧ coefficientAt Q 34 44 + highAt Q 34 45 - 10 * highAt Q 34 44 ≤ 9 at h
  have hc0 : coefficientAt Q 34 44 = 10 :=
    coefficientAt_right Q 34 (by decide) (hQ 34 (by decide)) 44 (by decide)
  simp only [hc0] at h
  omega

theorem row_5762 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ((-1) * (lowAt Q 34 44) + (10) * (lowAt Q 34 45) + (-1) * (coefficientAt Q 34 43) + (-1) * (highAt Q 34 44) + (10) * (highAt Q 34 43)) = (5) := by
  have hlen : (edge Q 34).J.length = 24 :=
    source_length Q 34 (by decide) (hQ 34 (by decide))
  have h := extended_transition Q hQ 34 44 (by decide) (by decide)
    (hE 34 (by decide)) (by rw [hlen]; decide)
  change coefficientAt Q 35 44 =
    coefficientAt Q 34 44 + lowAt Q 34 44 - 10 * lowAt Q 34 45 +
    coefficientAt Q 34 43 + highAt Q 34 44 - 10 * highAt Q 34 43 at h
  have hc0 : coefficientAt Q 35 44 = 5 :=
    coefficientAt_right Q 35 (by decide) (hQ 35 (by decide)) 44 (by decide)
  have hc1 : coefficientAt Q 34 44 = 10 :=
    coefficientAt_right Q 34 (by decide) (hQ 34 (by decide)) 44 (by decide)
  simp only [hc0, hc1] at h
  omega

end N76PhysicalBridge.SourceRows

import P196.SeamPeriod76.PhysicalNormalizationBridge.ExtendedStep

namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11 LatticeBand

def coefficientAt (Q : Nat → List Nat) (t c : Nat) : Int :=
  extendedCoeff (edge Q t) (c - 22)
def lowAt (Q : Nat → List Nat) (t c : Nat) : Int :=
  extendedLowCarry (edge Q t) (c - 22)
def highAt (Q : Nat → List Nat) (t c : Nat) : Int :=
  extendedHighCarry (edge Q t) (c - 22)

def junctionSize (t : Nat) : Nat := displacement t + 18 + (pieces t).right.length

private theorem target_shape_checked : ∀ t : Fin 75,
    junctionSize t.val ≤ junctionSize (t.val + 1) ∧
    ((trims t.val).pJR = 0 → junctionSize t.val < junctionSize (t.val + 1)) := by decide

theorem target_read_extended (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (t : Nat) (ht : t < 75) (i : Nat) (hi : i ≤ (edge Q t).J.length) :
    ((edge Q t).J2 ++ rp (edge Q t).V2 (edge Q t).pJR).getD i 0 =
      extendedCoeff (edge Q (t + 1)) i := by
  have hl := source_length Q t (by omega) (hQ t (by omega))
  have hr := source_length Q (t + 1) (by omega) (hQ (t + 1) (by omega))
  have hs := target_shape_checked ⟨t, ht⟩
  change junctionSize t ≤ junctionSize (t + 1) ∧
    ((trims t).pJR = 0 → junctionSize t < junctionSize (t + 1)) at hs
  change (edge Q t).J.length = junctionSize t at hl
  change (edge Q (t + 1)).J.length = junctionSize (t + 1) at hr
  by_cases hil : i < (edge Q (t + 1)).J.length
  · change (((edge Q (t + 1)).J ++ rp (edge Q (t + 1)).V (trims t).pJR).getD i 0) = _
    simp only [extendedCoeff, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hil]
  · have hp : (trims t).pJR = 1 := by
      have hb : (trims t).pJR ≤ 1 := by simp only [trims]; omega
      omega
    change (((edge Q (t + 1)).J ++ rp (edge Q (t + 1)).V (trims t).pJR).getD i 0) = _
    simp only [hp, rp, List.append_nil, extendedCoeff]

theorem extended_transition (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (t c : Nat) (ht : t < 75) (hc : 23 ≤ c)
    (hE : mwedgeOK 10 (edge Q t) = true)
    (hi : c - 22 ≤ (edge Q t).J.length) :
    coefficientAt Q (t + 1) c =
      coefficientAt Q t c + lowAt Q t c - 10 * lowAt Q t (c + 1) +
      coefficientAt Q t (c - growth t) + highAt Q t (c - growth t + 1) -
        10 * highAt Q t (c - growth t) := by
  have hp : (edge Q t).pJL = 1 := outer_trim_one t (by omega)
  have hu : (edge Q t).U2.length = (edge Q t).U.length := by
    change (pieces (t + 1)).U.length = (pieces t).U.length
    rw [outer_length, outer_length]
  have hg := actual_growth Q t hE
  have hg1 : growth t ≤ 1 := by unfold growth; omega
  have hv : 0 < (edge Q t).V.length := List.length_pos_iff.mpr (mwedgeOK_sound hE).1.neV
  have hil : c - 22 < ((edge Q t).J ++ (edge Q t).V).length := by
    simp only [List.length_append]; omega
  have hir : c - 22 - growth t < ((edge Q t).J ++ (edge Q t).V).length := by omega
  have hsum := checked_tail_extended hE hp hu (c - 22) hi (by rw [hg]; omega)
  rw [hg, target_read_extended Q hQ t ht (c - 22) hi] at hsum
  have hlstep := extendedLow_step (edge Q t) (c - 22) hil
  have hrstep := extendedHigh_step (edge Q t) (c - 22 - growth t) hir
  have hldiv := Nat.mod_add_div
    (extendedCoeff (edge Q t) (c - 22) + extendedLowCarry (edge Q t) (c - 22)) 10
  have hrdiv := Nat.mod_add_div
    (extendedCoeff (edge Q t) (c - 22 - growth t) +
      extendedHighCarry (edge Q t) (c - 22 - growth t + 1)) 10
  have h1 : c + 1 - 22 = c - 22 + 1 := by omega
  have h2 : c - growth t - 22 = c - 22 - growth t := by omega
  have h3 : c - growth t + 1 - 22 = c - 22 - growth t + 1 := by omega
  simp only [coefficientAt, lowAt, highAt, h1, h2, h3]
  omega

theorem source_low_interval (Q : Nat → List Nat) (t c : Nat) (hc : 22 ≤ c)
    (hi : c - 22 < ((edge Q t).J ++ (edge Q t).V).length) :
    0 ≤ coefficientAt Q t c + lowAt Q t c - 10 * lowAt Q t (c + 1) ∧
    coefficientAt Q t c + lowAt Q t c - 10 * lowAt Q t (c + 1) ≤ 9 := by
  have h1 : c + 1 - 22 = c - 22 + 1 := by omega
  simpa only [coefficientAt, lowAt, h1] using extended_low_interval (edge Q t) (c - 22) hi

theorem source_high_interval (Q : Nat → List Nat) (t c : Nat) (hc : 22 ≤ c)
    (hi : c - 22 < ((edge Q t).J ++ (edge Q t).V).length) :
    0 ≤ coefficientAt Q t c + highAt Q t (c + 1) - 10 * highAt Q t c ∧
    coefficientAt Q t c + highAt Q t (c + 1) - 10 * highAt Q t c ≤ 9 := by
  have h1 : c + 1 - 22 = c - 22 + 1 := by omega
  simpa only [coefficientAt, highAt, h1] using extended_high_interval (edge Q t) (c - 22) hi

end N76PhysicalBridge

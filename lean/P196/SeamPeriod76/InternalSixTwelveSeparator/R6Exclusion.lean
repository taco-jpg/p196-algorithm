import P196.SeamPeriod76.InternalSixTwelveSeparator.R6PhysicalClock
import P196.SeamPeriod76.InternalSixTwelveSeparator.R6Separator

/-! The proposed two-cell 6/12 separator cannot occur in an accepted original
N76 width18 seam sequence. The proof propagates a finite clock implication
through the actual moving coordinates and reaches a fixed outer coefficient.
It does not use the MILP outcome, modulo11 restrictions or independent ports. -/
namespace N76Construction.R6Separator

open Agent120.Neutral MovingWall N76AssemblyMod11 N76PhysicalBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def Clock (Q : Nat → List Nat) (t c : Nat) : Prop :=
  P Q t c = 6 ∧ P Q (t + 1) c = 12

private theorem displacement_mono {t u : Nat} (h : t ≤ u) :
    displacement t ≤ displacement u := by
  unfold displacement
  omega

private theorem seam_read (Q : Nat → List Nat) (h : Shape Q)
    (t c : Nat) (ht : t < 76)
    (hc : 22 + displacement t ≤ c) (hu : c < 40 + displacement t) :
    P Q t c = ((Q t).getD (c - (22 + displacement t)) 0 : Int) := by
  have hl := source_left_length t ht
  have hq := (h t ht).1
  have hn : coeff (edge Q t) (c - 22) =
      (Q t).getD (c - (22 + displacement t)) 0 := by
    change (((pieces t).left ++ Q (t % 76)) ++ (pieces t).right).getD (c - 22) 0 = _
    rw [Nat.mod_eq_of_lt ht]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp only [List.length_append, hl, hq]; omega)]
    rw [List.getElem?_append_right (by omega : (pieces t).left.length ≤ c - 22), hl]
    congr 2
    omega
  exact congrArg Int.ofNat hn

private theorem initial_clock (Q : Nat → List Nat) (h : Shape Q)
    (t c : Nat) (ht : t + 1 < 76) (he : t % 2 = 0)
    (hl : 22 + displacement (t + 1) + 8 ≤ c)
    (hu : c ≤ 22 + displacement t + 9) : Clock Q t c := by
  have hd := displacement_mono (show t ≤ t + 1 by omega)
  have h0 := h t (by omega)
  have h1 := h (t + 1) ht
  have ho : (t + 1) % 2 = 1 := by omega
  have pc0 := seam_read Q h t c (by omega) (by omega) (by omega)
  have pc1 := seam_read Q h (t + 1) c ht (by omega) (by omega)
  have i0 : c - (22 + displacement t) = 8 ∨ c - (22 + displacement t) = 9 := by omega
  have i1 : c - (22 + displacement (t + 1)) = 8 ∨
      c - (22 + displacement (t + 1)) = 9 := by omega
  constructor
  · rcases i0 with h8 | h9
    · rw [h8, h0.2.1] at pc0
      simpa only [coefficient, he, if_pos] using pc0
    · rw [h9, h0.2.2] at pc0
      simpa only [coefficient, he, if_pos] using pc0
  · rcases i1 with h8 | h9
    · rw [h8, h1.2.1] at pc1
      simpa only [coefficient, ho, show ¬ (1 = 0) by decide, if_false] using pc1
    · rw [h9, h1.2.2] at pc1
      simpa only [coefficient, ho, show ¬ (1 = 0) by decide, if_false] using pc1

private theorem clock_pair_left (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (t c : Nat) (ht : 2 ≤ t) (hu : t + 3 < 76) (he : t % 2 = 0)
    (hc : 24 ≤ c) (hci : c + 1 < 40 + displacement (t - 2))
    (hprev : Clock Q (t - 2) (c + 1)) (hmid : Clock Q t (c + 1))
    (hnext : Clock Q (t + 2) (c + 1)) : Clock Q t c := by
  have hm : t - 2 + 2 = t := by omega
  have hm3 : t - 2 + 3 = t + 1 := by omega
  have hp := clock_left_step Q hQ hE (t - 2) (c + 1)
    (by omega) (by omega) (by omega) hci hprev.1 hprev.2
    (by simpa only [hm] using hmid.1) (by simpa only [hm3] using hmid.2)
  have hn := clock_left_step Q hQ hE t (c + 1) hu he (by omega)
    (by have hd := displacement_mono (show t - 2 ≤ t by omega); omega)
    hmid.1 hmid.2 hnext.1 (by simpa only [Nat.add_assoc] using hnext.2)
  constructor
  · simpa only [hm, Nat.add_sub_cancel] using hp.2
  · simpa only [Nat.add_sub_cancel] using hn.1

/-- A closed-form finite cone of forced coefficients. The moving-coordinate
inequalities are proved arithmetically, not assumed as a fixed-cut boundary. -/
private theorem expanded_clock (Q : Nat → List Nat) (h : Shape Q)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (k : Nat) : ∀ t c : Nat,
      t % 2 = 0 → 2 * k ≤ t → t + 2 * k + 1 < 76 → 24 ≤ c →
      22 + displacement (t + 2 * k + 1) + 8 ≤ c + k →
      c ≤ 22 + displacement t + 9 → Clock Q t c := by
  have hQ : ∀ t, t < 76 → (Q t).length = 18 := fun t ht => (h t ht).1
  induction k with
  | zero =>
      intro t c he ht hu hc hl hr
      apply initial_clock Q h t c (by omega) he
      · simpa only [Nat.mul_zero, Nat.add_zero] using hl
      · exact hr
  | succ k ih =>
      intro t c he ht hu hc hl hr
      by_cases hcut : c + 1 ≤ 22 + displacement (t - 2) + 9
      · have hp : Clock Q (t - 2) (c + 1) := by
          apply ih (t - 2) (c + 1) (by omega) (by omega) (by omega) (by omega)
          · have hd := displacement_mono
              (show t - 2 + 2 * k + 1 ≤ t + 2 * (k + 1) + 1 by omega)
            omega
          · exact hcut
        have hm : Clock Q t (c + 1) := by
          apply ih t (c + 1) he (by omega) (by omega) (by omega)
          · have hd := displacement_mono
              (show t + 2 * k + 1 ≤ t + 2 * (k + 1) + 1 by omega)
            omega
          · have hd := displacement_mono (show t - 2 ≤ t by omega)
            omega
        have hn : Clock Q (t + 2) (c + 1) := by
          apply ih (t + 2) (c + 1) (by omega) (by omega) (by omega) (by omega)
          · have heq : t + 2 + 2 * k + 1 = t + 2 * (k + 1) + 1 := by omega
            rw [heq]
            omega
          · have hd := displacement_mono (show t - 2 ≤ t + 2 by omega)
            omega
        exact clock_pair_left Q hQ hE t c (by omega) (by omega) he hc
          (by omega) hp hm hn
      · apply ih t c he (by omega) (by omega) hc
        · have hslow : displacement (t + 2 * k + 1) ≤
              displacement (t - 2) + k + 1 := by
            unfold displacement
            omega
          omega
        · exact hr

/-- This literal is inside the known left padding, before the phase24 seam. -/
theorem outer_coefficient_24 (Q : Nat → List Nat) : P Q 24 24 = 1 := by
  rfl

/-- The exact separator ansatz is impossible under the original 76 accepted
N76 edges. This excludes only that ansatz, not all N76 seams or Lychrel numbers. -/
theorem no_internal_r6_separator (Q : Nat → List Nat)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) : ¬ Shape Q := by
  intro h
  have hp := expanded_clock Q h hE 12 24 24 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hf := outer_coefficient_24 Q
  have : (1 : Int) = 6 := hf.symm.trans hp.1
  omega

#print axioms outer_coefficient_24
#print axioms no_internal_r6_separator

end N76Construction.R6Separator

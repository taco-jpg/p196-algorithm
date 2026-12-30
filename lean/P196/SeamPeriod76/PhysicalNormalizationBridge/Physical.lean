import P196.SeamPeriod76.PhysicalNormalizationBridge.Transitions
import P196.SeamPeriod76.PhysicalNormalizationBridge.Geometry

namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11 LatticeBand

/-- Original model column coordinates, in the actual junction. -/
def P (Q : Nat → List Nat) (t c : Nat) : Int := coeff (edge Q t) (c - 22)
def A (Q : Nat → List Nat) (t c : Nat) : Int := lowCarry (edge Q t) (c - 22)
def B (Q : Nat → List Nat) (t c : Nat) : Int := highCarry (edge Q t) (c - 22)

private theorem root_gamma_checked : ∀ t : Fin 8, ∀ e : Fin 2,
    (norm 10 (rootHeads.getD t.val []).reverse e.val).2 = 1 - t.val % 2 := by decide

private theorem outer_lengths_checked : ∀ t : Fin 8,
    (outerBands.getD t.val []).length = 20 := by decide

theorem outer_length (t : Nat) : (pieces t).U.length = 20 :=
  outer_lengths_checked ⟨t % 8, Nat.mod_lt _ (by decide)⟩

theorem actual_growth (Q : Nat → List Nat) (t : Nat)
    (hE : mwedgeOK 10 (edge Q t) = true) :
    mwGam 10 (edge Q t).B (edge Q t).U (edge Q t).J
      (edge Q t).V (edge Q t).C = growth t := by
  have hh := (mwedgeOK_sound hE).1
  have hp := hh.cUb_le
  have h := root_gamma_checked ⟨t % 8, Nat.mod_lt _ (by decide)⟩
    ⟨mwcUb 10 (edge Q t).B (edge Q t).U (edge Q t).J
      (edge Q t).V (edge Q t).C, by omega⟩
  have hm : (t % 8) % 2 = t % 2 := by omega
  simpa only [mwGam, growth, hm] using h

theorem outer_trim_one (t : Nat) (ht : t < 76) : (trims t).pJL = 1 := by
  have hs : displacement t < 20 := by unfold displacement; omega
  have hn : displacement (t + 1) < 20 := by unfold displacement; omega
  simp only [trims, Nat.div_eq_of_lt hs, Nat.div_eq_of_lt hn]

theorem source_left_length (t : Nat) (ht : t < 76) :
    (pieces t).left.length = displacement t := by
  have hs : displacement t < 20 := by unfold displacement; omega
  have hl := outer_length t
  change ((pieces t).U.take (displacement t % 20)).length = displacement t
  rw [List.length_take, hl, Nat.mod_eq_of_lt hs, Nat.min_eq_left (by omega)]

theorem lowDigit_value (E : MWEdge) (i : Nat) (hi : i < E.J.length) :
    (lowDigit E i : Int) = (coeff E i : Int) + lowCarry E i - 10 * lowCarry E (i + 1) := by
  have h := lowCarry_step E i hi
  have hd := Nat.mod_add_div (coeff E i + lowCarry E i) 10
  unfold lowDigit
  omega

theorem highDigit_value (E : MWEdge) (i : Nat) (hi : i < E.J.length) :
    (highDigit E i : Int) = (coeff E i : Int) + highCarry E (i + 1) - 10 * highCarry E i := by
  have h := highCarry_step E i hi
  have hd := Nat.mod_add_div (coeff E i + highCarry E (i + 1)) 10
  unfold highDigit
  omega

/-- Actual checked-edge recurrence; all readings remain within their junctions. -/
theorem physical_transition (Q : Nat → List Nat) (t c : Nat)
    (ht : t < 76) (hc : 23 ≤ c)
    (hE : mwedgeOK 10 (edge Q t) = true)
    (hi : c - 22 < (edge Q t).J.length)
    (hj : c - 22 < (edge Q (t + 1)).J.length) :
    P Q (t + 1) c =
      P Q t c + A Q t c - 10 * A Q t (c + 1) +
      P Q t (c - growth t) + B Q t (c - growth t + 1) - 10 * B Q t (c - growth t) := by
  have hp : (edge Q t).pJL = 1 := outer_trim_one t ht
  have hu : (edge Q t).U2.length = (edge Q t).U.length := by
    change (pieces (t + 1)).U.length = (pieces t).U.length
    rw [outer_length, outer_length]
  have hg := actual_growth Q t hE
  have hg1 : growth t ≤ 1 := by unfold growth; omega
  have hsum := checked_nextJ_digit hE hp hu (c - 22) hi hj (by rw [hg]; omega)
  rw [hg] at hsum
  have hk : c - 22 - growth t < (edge Q t).J.length := by omega
  have hsumI := congrArg Int.ofNat hsum
  change ((edge Q t).J2.getD (c - 22) 0 : Int) =
    (lowDigit (edge Q t) (c - 22) : Int) +
    (highDigit (edge Q t) (c - 22 - growth t) : Int) at hsumI
  rw [lowDigit_value _ _ hi, highDigit_value _ _ hk] at hsumI
  have h1 : c + 1 - 22 = c - 22 + 1 := by omega
  have h2 : c - growth t - 22 = c - 22 - growth t := by omega
  have h3 : c - growth t + 1 - 22 = c - 22 - growth t + 1 := by omega
  simp only [P, A, B, h1, h2, h3]
  change ((edge Q t).J2.getD (c - 22) 0 : Int) = _
  omega

theorem physical_low_interval (Q : Nat → List Nat) (t c : Nat) (hc : 22 ≤ c)
    (hi : c - 22 < (edge Q t).J.length) :
    0 ≤ P Q t c + A Q t c - 10 * A Q t (c + 1) ∧
    P Q t c + A Q t c - 10 * A Q t (c + 1) ≤ 9 := by
  have h1 : c + 1 - 22 = c - 22 + 1 := by omega
  simpa only [P, A, h1] using low_digit_interval (edge Q t) (c - 22) hi

theorem physical_high_interval (Q : Nat → List Nat) (t c : Nat) (hc : 22 ≤ c)
    (hi : c - 22 < (edge Q t).J.length) :
    0 ≤ P Q t c + B Q t (c + 1) - 10 * B Q t c ∧
    P Q t c + B Q t (c + 1) - 10 * B Q t c ≤ 9 := by
  have h1 : c + 1 - 22 = c - 22 + 1 := by omega
  simpa only [P, B, h1] using high_digit_interval (edge Q t) (c - 22) hi

end N76PhysicalBridge

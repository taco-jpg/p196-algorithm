import P196.SeamPeriod76.PhysicalNormalizationBridge.Extended
import P196.SeamPeriod152.CycleLift.Lift

/-! Actual carry coordinates for the original two-lap fixture. The numerical
column origin is22; source seams use their genuine modulo152 indices. All
readings below normalize the original full junction, without free ports. -/
namespace N152CarryCoordinates

open Agent120.Neutral MovingWall LatticeBand N76AssemblyMod11 N76CycleLift N152Audit

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def leftColumn (t : Nat) : Nat := 22 + displacement t
def rightColumn (t : Nat) : Nat := leftColumn t + 18

def coefficientAt (Q : Nat → List Nat) (t c : Nat) : Nat :=
  N76PhysicalBridge.coeff (edge152 Q t) (c - 22)
def lowAt (Q : Nat → List Nat) (t c : Nat) : Nat :=
  N76PhysicalBridge.lowCarry (edge152 Q t) (c - 22)
def highAt (Q : Nat → List Nat) (t c : Nat) : Nat :=
  N76PhysicalBridge.highCarry (edge152 Q t) (c - 22)

/-- The original model's floor(20t/152) convention agrees exactly. -/
theorem original_left_column (t : Nat) :
    leftColumn t = 22 + t * 20 / 152 := by
  rw [leftColumn, displacement_rate]

theorem columns_shift76 (t : Nat) :
    leftColumn (t + 76) = leftColumn t + 10 ∧
      rightColumn (t + 76) = rightColumn t + 10 := by
  simp only [leftColumn, rightColumn, displacement_shift76]
  omega

theorem source_left_length (t : Nat) (ht : t < 152) :
    (pieces t).left.length = displacement t := by
  have hs : displacement t < 20 := by unfold displacement; omega
  have hl := N76PhysicalBridge.outer_length t
  change ((pieces t).U.take (displacement t % 20)).length = displacement t
  rw [List.length_take, hl, Nat.mod_eq_of_lt hs, Nat.min_eq_left (by omega)]

private theorem low_local (t : Nat) (S Z : List Nat) :
    N76PhysicalBridge.lowCarry (localEdge t S Z)
      ((pieces t).left.length + S.length) = (seamLow t S).2 := by
  change (norm 10 ((junction (pieces t) S).take
    ((pieces t).left.length + S.length))
    (mwcU 10 (pieces t).B (pieces t).U)).2 = _
  have hl : (pieces t).left.length + S.length =
      ((pieces t).left ++ S).length := by simp only [List.length_append]
  rw [hl]
  simp only [junction, List.take_left, norm_append, seamLow, lowInlet]

private theorem high_local (t : Nat) (S Z : List Nat) (k : Nat)
    (hk : k ≤ S.length)
    (hE : mwedgeOK 10 (localEdge t S Z) = true) :
    N76PhysicalBridge.highCarry (localEdge t S Z)
      ((pieces t).left.length + k) =
      (norm 10 (S.drop k).reverse (highInlet t 0)).2 := by
  have hb := (mwedgeOK_sound hE).1.boundJ
  have hp := actual_high_port t S hb
  change (norm 10 ((junction (pieces t) S).drop
    ((pieces t).left.length + k)).reverse
    (mwcVb 10 (pieces t).B (pieces t).U (junction (pieces t) S)
      (pieces t).V (pieces t).C)).2 = _
  rw [junction, List.append_assoc, List.drop_append,
    List.drop_append_of_le_length hk, List.reverse_append, norm_append]
  simp only [junction, List.append_assoc] at hp
  simp only [Prod.snd, hp]

/-- Exact original numerical a_t_R coordinate, with the actual full-source
forward carry rather than a separately chosen seam port. -/
theorem low_at_right (Q : Nat → List Nat) (t : Nat) (ht : t < 152)
    (hQ : (Q t).length = 18) :
    lowAt Q t (rightColumn t) = (seamLow t (Q t)).2 := by
  have hc : rightColumn t - 22 = (pieces t).left.length + (Q t).length := by
    rw [source_left_length t ht, hQ]
    simp only [rightColumn, leftColumn]
    omega
  unfold lowAt
  rw [hc]
  simpa only [edge152, localEdge, Nat.mod_eq_of_lt ht] using
    low_local t (Q t) (Q ((t + 1) % 152))

/-- The high coordinate at offsetk reads the normalized suffix beginning at
that offset. In particular k=0 and k=1 are the moving-cut triple's two carries. -/
theorem high_at_offset (Q : Nat → List Nat) (t : Nat) (ht : t < 152)
    (k : Nat) (hk : k ≤ (Q t).length)
    (hE : mwedgeOK 10 (edge152 Q t) = true) :
    highAt Q t (leftColumn t + k) =
      (norm 10 ((Q t).drop k).reverse (highInlet t 0)).2 := by
  have hc : leftColumn t + k - 22 = (pieces t).left.length + k := by
    rw [source_left_length t ht]
    simp only [leftColumn]
    omega
  have he : mwedgeOK 10 (localEdge t (Q t) (Q ((t + 1) % 152))) = true := by
    simpa only [edge152, localEdge, Nat.mod_eq_of_lt ht] using hE
  unfold highAt
  rw [hc]
  simpa only [edge152, localEdge, Nat.mod_eq_of_lt ht] using
    high_local t (Q t) (Q ((t + 1) % 152)) k hk he

theorem high_at_left (Q : Nat → List Nat) (t : Nat) (ht : t < 152)
    (hE : mwedgeOK 10 (edge152 Q t) = true) :
    highAt Q t (leftColumn t) = (seamHigh t (Q t)).2 := by
  simpa only [Nat.add_zero, List.drop_zero, seamHigh] using
    high_at_offset Q t ht 0 (by omega) hE

theorem coefficient_at_left (Q : Nat → List Nat) (t : Nat) (ht : t < 152)
    (hne : Q t ≠ []) :
    coefficientAt Q t (leftColumn t) = (Q t).getD 0 0 := by
  have hc : leftColumn t - 22 = (pieces t).left.length := by
    rw [source_left_length t ht]
    simp only [leftColumn]
    omega
  unfold coefficientAt N76PhysicalBridge.coeff
  rw [hc]
  change ((pieces t).left ++ Q (t % 152) ++ (pieces t).right).getD
    (pieces t).left.length 0 = _
  rw [Nat.mod_eq_of_lt ht, List.append_assoc]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.sub_self]
  have hlen : 0 < (Q t).length := List.length_pos_iff.mpr hne
  rw [List.getElem?_append_left hlen]

/-- Original edge transport on unchanged source and target words. This covers
canonical76 as well: its second lap is the actual absolute152 return edge. -/
theorem accepted_lap_edge (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t : Nat) (ht : t ≤ 76) (j : Fin 2) :
    mwedgeOK 10 (localEdge t (Q ((t + 76 * j.val) % 152))
      (Q ((t + 76 * j.val + 1) % 152))) = true := by
  have hj : j.val = 0 ∨ j.val = 1 := by omega
  rcases hj with hj | hj
  · simpa only [edge152, localEdge, hj, Nat.mul_zero, Nat.add_zero] using
      all456_from_first152 Q hE t (by omega)
  · have he := all456_from_first152 Q hE (t + 76) (by omega)
    have hb := first152_seams_bounded Q hE ((t + 76) % 152)
      (Nat.mod_lt _ (by decide))
    have hs := localEdge_shift76_variable t (by omega)
      (Q ((t + 76) % 152)) (Q ((t + 76 + 1) % 152)) hb
    simpa only [hj, Nat.mul_one] using hs.mp he

/-- Exact normalization transport; only the phase is shifted, never the word. -/
theorem low_phase_lap (t : Nat) (ht : t ≤ 76) (j : Fin 2) (S : List Nat) :
    seamLow ((t + 76 * j.val) % 152) S = seamLow t S := by
  have hj : j.val = 0 ∨ j.val = 1 := by omega
  rcases hj with hj | hj
  · simp only [hj, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega : t < 152)]
  · simp only [hj, Nat.mul_one]
    by_cases ht' : t < 76
    · rw [Nat.mod_eq_of_lt (by omega : t + 76 < 152), seamLow_shift76]
    · have he : t = 76 := by omega
      subst t
      simpa only [Nat.reduceAdd, Nat.reduceMod] using (seamLow_shift76 0 S).symm

#print axioms original_left_column
#print axioms columns_shift76
#print axioms source_left_length
#print axioms low_at_right
#print axioms high_at_offset
#print axioms high_at_left
#print axioms coefficient_at_left
#print axioms accepted_lap_edge
#print axioms low_phase_lap
end N152CarryCoordinates

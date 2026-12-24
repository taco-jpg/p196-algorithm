import P196.X07AdaptiveZeros.FrontPairInitialSlack

/-! A physical terminal consumer for a no-adjacent-zero certificate.
The hypothesis concerns the same actual phase16 descendant as its width
and tracked gap. The separate ordinary adapter must supply it from the
complete word; no seventh-predecessor assertion is hidden here. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
set_option Elab.async false

/-- A no-adjacent-zero certificate strictly before s>r limits the
tracked zero gap, whose endpoints satisfy8<=lo andhi<=r, to one cell. -/
theorem regular_gap_le_one_of_no_adjacent_zero (r h s : Nat)
    (hr : 20≤r) (hrs : r<s)
    (hno : ∀ i, 2≤i → i+1<s →
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i=0 →
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 (i+1)≠0) :
    gapLength (regularGap r h)≤1 := by
  have hlen := phase16_length r (by omega)
  have hlo := gapBounds_lower (regularColumns r) (phaseWord 16 r).length 8 r h
  have hhi := gapBounds_upper (regularColumns r) (phaseWord 16 r).length 8 r h
  change 8≤(regularGap r h).1 at hlo
  change (regularGap r h).2≤r at hhi
  have hz := zero_gap_trajectory (regularColumns r) (phaseWord 16 r).length 8 r h
    (regular_admissible r) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change Band (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
    (regularGap r h).1 (regularGap r h).2 0 at hz
  by_cases hsmall : gapLength (regularGap r h)≤1
  · exact hsmall
  · have hpair : (regularGap r h).1+1<(regularGap r h).2 := by
      unfold gapLength at hsmall
      omega
    have hzero := hz (regularGap r h).1 (Nat.le_refl _) (by omega)
    have hnext := hz ((regularGap r h).1+1) (by omega) hpair
    exact False.elim (hno (regularGap r h).1 (by omega) (by omega) hzero hnext)

/-- The first two source widths are even. A supplied odd physical width
places the descendant after the retained two-step initial prefix. -/
theorem regular_model_odd_width_after_two (r h s : Nat) (hr : 20≤r)
    (hwidth : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+1) :
    2≤h := by
  have hlen := phase16_length r (by omega)
  by_cases hh : 2≤h
  · exact hh
  · have hcases : h=0 ∨ h=1 := by omega
    rcases hcases with rfl | rfl
    · change (phaseWord 16 r).length=2*s+1 at hwidth
      omega
    · have hg := (regular_first_outer_transition r hr).2.1
      change nextWidth (regularColumns r) (phaseWord 16 r).length=2*s+1 at hwidth
      simp only [nextWidth,hg,if_true] at hwidth
      omega

/-- Conditional on the actual complete-word no-adjacent-zero statement,
the odd-width ancestor gives constant100. No extra time premise is used. -/
theorem regular_front_pair_no_adjacent_zero_charge (r h s : Nat)
    (hr : 20≤r)
    (hwidth : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+1)
    (hno : ∀ i, 2≤i → i+1<s →
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i=0 →
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 (i+1)≠0) :
    41*r+100≤34*s := by
  have hlen := phase16_length r (by omega)
  have hmono := iter_width (regularColumns r) (phaseWord 16 r).length h
    (regular_admissible r)
  have hrs : r<s := by omega
  have hgap := regular_gap_le_one_of_no_adjacent_zero r h s hr hrs hno
  have hh := regular_model_odd_width_after_two r h s hr hwidth
  have hcharge := regular_residual_gap_initial_slack_charge r h s 1 1
    hr hh (by omega) hgap
  omega

#print axioms regular_gap_le_one_of_no_adjacent_zero
#print axioms regular_model_odd_width_after_two
#print axioms regular_front_pair_no_adjacent_zero_charge
end X07AdaptiveZeros

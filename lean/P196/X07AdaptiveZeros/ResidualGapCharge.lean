import P196.X07AdaptiveZeros.FrontPairReturn

/-! Terminal information about the actual phase-sixteen regular trajectory.
Only coefficients below the tracked upper endpoint can keep its gap alive.
The residual-gap bound reuses the established total live potential and its
zero initial value; it introduces no new telescope or return assumption. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
set_option Elab.async false

/-- Positivity below any bound covering r excludes the entire tracked gap,
because its upper endpoint never exceeds its initial value r. -/
theorem regular_gap_empty_of_model_positive_below (r h B : Nat)
    (hr : 20≤r) (hrB : r≤B)
    (hpositive : ∀ i, i<B →
      0<(iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i) :
    ¬(regularGap r h).1<(regularGap r h).2 := by
  have hlen := phase16_length r (by omega)
  have hhi := gapBounds_upper (regularColumns r) (phaseWord 16 r).length 8 r h
  change (regularGap r h).2≤r at hhi
  have hz := zero_gap_trajectory (regularColumns r) (phaseWord 16 r).length 8 r h
    (regular_admissible r) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change Band (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
    (regularGap r h).1 (regularGap r h).2 0 at hz
  intro hgap
  have hzero := hz (regularGap r h).1 (Nat.le_refl _) hgap
  have hpos := hpositive (regularGap r h).1 (by omega)
  omega

theorem regular_gap_empty_of_model_positive_below_r (r h : Nat)
    (hr : 20≤r)
    (hpositive : ∀ i, i<r →
      0<(iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i) :
    ¬(regularGap r h).1<(regularGap r h).2 :=
  regular_gap_empty_of_model_positive_below r h r hr (Nat.le_refl _) hpositive

/-- A residual-gap terminal charge on the same actual trajectory. Here
s and c supply a width cap and k supplies a gap-length cap. No return,
terminal positivity or terminal empty-gap hypothesis is assumed. -/
theorem regular_residual_gap_terminal_charge (r h s c k : Nat)
    (hr : 20≤r)
    (hwidth : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1≤2*s+c)
    (hgap : gapLength (regularGap r h)≤k) :
    41*r+114≤34*s+17*c+7*k := by
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_front_pair_potential r hr
  have hp := live_front_pair_potential_trajectory (regularColumns r)
    (phaseWord 16 r).length 8 r h (regular_admissible r) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change 14*(r-8)+liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h+34*(phaseWord 16 r).length≤
    14*gapLength (regularGap r h)+liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
        34*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hinit] at hp
  omega

theorem regular_empty_gap_width_one_charge (r h s : Nat)
    (hr : 20≤r)
    (hwidth : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1≤2*s+1)
    (hempty : ¬(regularGap r h).1<(regularGap r h).2) :
    41*r+97≤34*s := by
  have hgap : gapLength (regularGap r h)≤0 := by
    unfold gapLength
    omega
  have hc := regular_residual_gap_terminal_charge r h s 1 0 hr hwidth hgap
  omega

theorem regular_two_cell_gap_width_one_charge (r h s : Nat)
    (hr : 20≤r)
    (hwidth : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1≤2*s+1)
    (hgap : gapLength (regularGap r h)≤2) :
    41*r+83≤34*s := by
  have hc := regular_residual_gap_terminal_charge r h s 1 2 hr hwidth hgap
  omega

#print axioms regular_gap_empty_of_model_positive_below
#print axioms regular_gap_empty_of_model_positive_below_r
#print axioms regular_residual_gap_terminal_charge
#print axioms regular_empty_gap_width_one_charge
#print axioms regular_two_cell_gap_width_one_charge
end X07AdaptiveZeros

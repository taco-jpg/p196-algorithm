import P196.X07AdaptiveZeros.FrontPairReturn
import P196.X07AdaptiveZeros.ThirdPredecessorTerminal
import P196.X07AdaptiveZeros.Reserves

/-! The actual third-predecessor alternatives refine the established
two-cell frontier charge. Width 2*s+2 gives the stronger constant 80.
The sole width 2*s+3 alternative has prefix [2,12] and retains the
already proved constant 63. No stronger bound is asserted on that branch.
The all-time wrapper reuses the existing return-time exclusion. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal CarryHistory PaperBandBudgets
open OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

/-- The existing live potential, evaluated at an empty tracked gap of
width 2*s+2. This is an actual trajectory statement, with no return
assumption needed once the width and emptiness data are supplied. -/
theorem regular_front_pair_charge_of_empty_gap_width_two (r h s : Nat)
    (hr : 20≤r)
    (hempty : ¬(regularGap r h).1<(regularGap r h).2)
    (hw : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2) :
    41*r+80≤34*s := by
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_front_pair_potential r hr
  have hgapLength : gapLength (regularGap r h)=0 := by
    unfold gapLength
    omega
  have hterminal : liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h=0 := by
    change liveFrontPairBoundaryPotential
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 (regularGap r h)=0
    exact if_neg hempty
  have hp := live_front_pair_potential_trajectory (regularColumns r)
    (phaseWord 16 r).length 8 r h (regular_admissible r) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change 14*(r-8)+liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h+34*(phaseWord 16 r).length≤
    14*gapLength (regularGap r h)+liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
        34*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hgapLength,hterminal,hinit,hw] at hp
  omega

/-- Every return three steps after a phase-sixteen descendant satisfies
the stronger charge or has the unique remaining wide prefix [2,12].
The constant-63 inequality in the second alternative is reused directly. -/
theorem regular_third_predecessor_front_pair_dichotomy (r h s : Nat)
    (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+3))=val 10 (W 10 s)) :
    41*r+80≤34*s ∨
      ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=2 ∧
        (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1=12 ∧
        (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+3 ∧
        41*r+63≤34*s) := by
  have hempty := regular_three_predecessor_gap_empty r h s hr he
  rcases regular_model_return_three_predecessor_prefix r h s hr he with hex | hthin
  · obtain ⟨h0,h1,hw⟩ := hex
    have hmono := iter_width (regularColumns r) (phaseWord 16 r).length h
      (regular_admissible r)
    have hlen := phase16_length r (by omega)
    have hs : 2≤s := by omega
    exact Or.inr ⟨h0,h1,hw,regular_late_return_front_pair_charge r (h+3) s hr hs he⟩
  · have hw : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2 := by
      rcases hthin with h14 | h49 | h414
      · exact h14.2.2
      · exact h49.2.2
      · exact h414.2.2
    exact Or.inl (regular_front_pair_charge_of_empty_gap_width_two r h s hr hempty hw)

/-- At every positive return time, the third-predecessor state is the
phase-sixteen trajectory at m-19. The pre-existing reserve bound supplies
the nonnegative clock alignment rather than adding a time hypothesis. -/
theorem regular_return_third_predecessor_front_pair_dichotomy (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    41*r+80≤34*s ∨
      ((iterPairs (regularColumns r) (phaseWord 16 r).length (m-19)).2 0=2 ∧
        (iterPairs (regularColumns r) (phaseWord 16 r).length (m-19)).2 1=12 ∧
        (iterPairs (regularColumns r) (phaseWord 16 r).length (m-19)).1=2*s+3 ∧
        41*r+63≤34*s) := by
  have heInt : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1) := by
    simpa only [W_value] using he
  have ht := return_time_bound r m s hr hm hs heInt
  have hclock : 16+((m-19)+3)=m := by omega
  apply regular_third_predecessor_front_pair_dichotomy r (m-19) s hr
  simpa only [hclock] using he

/-- Failure of the stronger charge isolates the exceptional actual
third-predecessor prefix. This is a necessary condition, not an exclusion
of that remaining branch. -/
theorem regular_return_front_pair_exceptional_prefix (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s))
    (hsmall : 34*s<41*r+80) :
    (iterPairs (regularColumns r) (phaseWord 16 r).length (m-19)).2 0=2 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length (m-19)).2 1=12 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length (m-19)).1=2*s+3 ∧
      41*r+63≤34*s := by
  rcases regular_return_third_predecessor_front_pair_dichotomy r m s hr hm hs he
    with hstrong | hex
  · omega
  · exact hex

#print axioms regular_front_pair_charge_of_empty_gap_width_two
#print axioms regular_third_predecessor_front_pair_dichotomy
#print axioms regular_return_third_predecessor_front_pair_dichotomy
#print axioms regular_return_front_pair_exceptional_prefix
end X07AdaptiveZeros

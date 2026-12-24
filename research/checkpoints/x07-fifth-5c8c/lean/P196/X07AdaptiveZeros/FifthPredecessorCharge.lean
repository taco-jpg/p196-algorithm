import P196.X07AdaptiveZeros.ThirdPredecessorCharge
import P196.X07AdaptiveZeros.ExceptionalFifthOrdinary

/-! Removal of the remaining wide third-predecessor charge branch.
The established third-predecessor dichotomy gives the stronger charge
directly unless its actual prefix is[2,12]. In that exceptional branch,
the separate complete-word fifth-predecessor theorem supplies positivity
and width2*s+2. The existing empty-gap charge then gives the same bound.

Every positive return time is covered. The pre-existing parameter-dependent
return_time_bound supplies enough actual history to choose h=m-21; no
external lower bound on the return time or free carry history is assumed. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal CarryHistory PaperBandBudgets
open OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

/-- Full positivity of a phase16 descendant exhausts its actual tracked
zero gap. This adapter is independent of which ancestor supplied positivity. -/
theorem regular_gap_empty_of_model_positive (r h : Nat) (hr : 20≤r)
    (hpositive : ∀ i,
      i<(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 →
      0<(iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i) :
    ¬(regularGap r h).1<(regularGap r h).2 := by
  have hlen := phase16_length r (by omega)
  have hwidth := iter_width (regularColumns r) (phaseWord 16 r).length h
    (regular_admissible r)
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

/-- The accepted charge is reused without another potential telescope. -/
theorem regular_front_pair_charge_of_positive_width_two (r h s : Nat)
    (hr : 20≤r)
    (hw : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2)
    (hpositive : ∀ i,
      i<(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 →
      0<(iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i) :
    41*r+80≤34*s :=
  regular_front_pair_charge_of_empty_gap_width_two r h s hr
    (regular_gap_empty_of_model_positive r h hr hpositive) hw

/-- The exceptional branch is charged at its positive fifth predecessor;
every other branch is already charged at the positive third predecessor. -/
theorem regular_fifth_predecessor_front_pair_charge (r h s : Nat)
    (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+5))=val 10 (W 10 s)) :
    41*r+80≤34*s := by
  have he3 : Lychrel196.orbit (val 10 (W 10 r)) (16+((h+2)+3))=
      val 10 (W 10 s) := by
    simpa only [show (h+2)+3=h+5 by omega] using he
  rcases regular_third_predecessor_front_pair_dichotomy r (h+2) s hr he3
      with hstrong | hexceptional
  · exact hstrong
  · obtain ⟨hzero,hone,_,_⟩ := hexceptional
    obtain ⟨hw,hpositive⟩ := regular_model_exceptional_fifth_data r h s hr he hzero hone
    exact regular_front_pair_charge_of_positive_width_two r h s hr hw hpositive

/-- No waiting-time premise is added: the existing reserve bound provides
the five actual predecessors after phase16 at every positive return. -/
theorem regular_return_front_pair_strong_charge (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    41*r+80≤34*s := by
  have heInt : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1) := by
    simpa only [W_value] using he
  have htime := return_time_bound r m s hr hm hs heInt
  have hclock : 16+((m-21)+5)=m := by omega
  apply regular_fifth_predecessor_front_pair_charge r (m-21) s hr
  simpa only [hclock] using he

theorem integer_return_front_pair_strong_charge (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 41*r+80≤34*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_front_pair_strong_charge r m s hr hm hs he

theorem alltime_fixed_shift_front_pair_strong_charge (r c : Nat) (hr : 20≤r)
    (hc : 34*c<7*r+80) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have hcharge := integer_return_front_pair_strong_charge r m (r+c)
    hr hm (by omega) he
  omega

#print axioms regular_gap_empty_of_model_positive
#print axioms regular_front_pair_charge_of_positive_width_two
#print axioms regular_fifth_predecessor_front_pair_charge
#print axioms regular_return_front_pair_strong_charge
#print axioms integer_return_front_pair_strong_charge
#print axioms alltime_fixed_shift_front_pair_strong_charge
end X07AdaptiveZeros

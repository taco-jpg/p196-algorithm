import P196.X07AdaptiveZeros.TwoPredecessorOverflow
import P196.X07AdaptiveZeros.PredecessorCharge

/-!
UNVERIFIED RESEARCH DRAFT. The complete two-step predecessor positivity
result forces exhaustion of the existing tracked zero gap two steps before
the return. The established physical two-column inverse then supplies the
two possible prefixes and widths. The existing width-charge trajectory is
reused without a second telescoping argument.
-/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

theorem regular_two_predecessor_gap_empty (r h s : Nat)
    (hr : 20≤r) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+2))=val 10 (W 10 s)) :
    ¬(regularGap r h).1<(regularGap r h).2 := by
  obtain ⟨d,L,hc,hL,hzero⟩ := regular_gap_representation r h hr
  have hstep : Lychrel196.step (Lychrel196.step
      (Lychrel196.orbit (val 10 (W 10 r)) (16+h)))=val 10 (W 10 s) := by
    change Lychrel196.orbit (val 10 (W 10 r)) (((16+h)+1)+1)=val 10 (W 10 s)
    simpa only [show ((16+h)+1)+1=16+(h+2) by omega] using he
  have hpositive := regular_two_predecessor_model_positive _ L s d
    (DecimalDigits.columnSum d L) hc (fun _ _ => rfl) hs hstep
  intro hgap
  have hhi := gapBounds_upper (regularColumns r) (phaseWord 16 r).length 8 r h
  change (regularGap r h).2≤r at hhi
  have hz := hzero (regularGap r h).1 (Nat.le_refl _) hgap
  have hp := hpositive (regularGap r h).1 (by omega)
  omega

/-- These alternatives describe the actual model state two ordinary
additions before the return, including its physical width. -/
theorem regular_model_return_two_predecessor_prefix (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+2))=val 10 (W 10 s)) :
    ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=5 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1=4 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+3) ∨
    ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=9 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1=9 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2) := by
  have he' : Lychrel196.orbit (val 10 (W 10 r)) (16+((h+1)+1))=
      val 10 (W 10 s) := by
    simpa only [show (h+1)+1=h+2 by omega] using he
  obtain ⟨h0,h1,hw⟩ := regular_model_return_predecessor_prefix r (h+1) s hr he'
  let q := regularColumns r
  let L := (phaseWord 16 r).length
  have hlen : L=2*r+10 := phase16_length r (by omega)
  have ha := CarryHistory.iterPairs_admissible q L h (regular_admissible r)
  have hmono := PaperBandBudgets.iter_width q L h (regular_admissible r)
  have hL : 2≤(iterPairs q L h).1 := by omega
  have h0' : nextColumns (iterPairs q L h).2 (iterPairs q L h).1 0=10 := h0
  have h1' : nextColumns (iterPairs q L h).2 (iterPairs q L h).1 1=9 := h1
  obtain ⟨ht,hg⟩ := outer_two_actual_transition (iterPairs q L h).2
    (iterPairs q L h).1 ha hL
  rw [h0',h1'] at ht
  have hinverse := outer_two_penultimate_inverse
    ((iterPairs q L h).2 0) ((iterPairs q L h).2 1)
    (carry (iterPairs q L h).2 ((iterPairs q L h).1-2))
    ha.2.1 (ha.2.2.1 0 (by omega)) (ha.2.2.1 1 (by omega))
    (carry_bounded (iterPairs q L h).2 (iterPairs q L h).1 ha.2.2.1
      ((iterPairs q L h).1-2) (by omega)) ht
  rw [hg] at hinverse
  have hwidth := PaperLowCenters.width_add_carry
    (iterPairs q L h).2 (iterPairs q L h).1 ha
  change (iterPairs q L (h+1)).1=(iterPairs q L h).1+
    carry (iterPairs q L h).2 (iterPairs q L h).1 at hwidth
  change (iterPairs q L (h+1)).1=2*s+3 at hw
  rcases hinverse with ⟨hp0,hp1,_,hg0⟩ | ⟨hp0,hp1,_,hg1⟩
  · refine Or.inl ⟨hp0,hp1,?_⟩
    change (iterPairs q L h).1=2*s+3
    omega
  · refine Or.inr ⟨hp0,hp1,?_⟩
    change (iterPairs q L h).1=2*s+2
    omega

theorem outer_two_two_predecessor_potentials :
    outerTwoPotential 5 4=16 ∧ outerTwoPotential 9 9=12 := by decide

/-- The nonoverflow branch gives 24*r+53<=20*s; the overflow branch
gives 24*r+55<=20*s. Both imply the stated common integral bound. -/
theorem regular_return_of_two_predecessor_gap_empty (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+2))=val 10 (W 10 s))
    (hempty : ¬(regularGap r h).1<(regularGap r h).2) :
    6*r+14≤5*s := by
  have hprefix := regular_model_return_two_predecessor_prefix r h s hr he
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_two_width_charge r hr
  have hgapLength : gapLength (regularGap r h)=0 := by
    unfold gapLength
    omega
  have hterminal : twoGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h=
      2*outerTwoPotential
        ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0)
        ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1) := by
    change liveBoundaryPotential
        (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        (regularGap r h)+_= _
    rw [liveBoundaryPotential,if_neg hempty,Nat.zero_add]
  have hp := two_gap_width_charge_trajectory (regularColumns r)
    (phaseWord 16 r).length 8 r h (regular_admissible r)
    (by omega) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change 4*(r-8)+twoGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h+10*(phaseWord 16 r).length≤
    4*gapLength (regularGap r h)+twoGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
        10*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hgapLength,hterminal,hinit] at hp
  rcases hprefix with ⟨h0,h1,hw⟩ | ⟨h0,h1,hw⟩
  · rw [h0,h1,outer_two_two_predecessor_potentials.1,hw] at hp
    omega
  · rw [h0,h1,outer_two_two_predecessor_potentials.2,hw] at hp
    omega

theorem regular_late_return_two_predecessor_charge (r h s : Nat)
    (hr : 20≤r) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    6*r+14≤5*s := by
  cases h with
  | zero =>
      have hgap : (regularGap r 0).1<(regularGap r 0).2 := by
        change 8<r
        omega
      exact False.elim (regular_no_return_of_gap r 0 s hr hgap he)
  | succ h =>
      cases h with
      | zero =>
          have hgap : (regularGap r 0).1<(regularGap r 0).2 := by
            change 8<r
            omega
          exact False.elim ((regular_predecessor_gap_empty r 0 s hr hs he) hgap)
      | succ h =>
          have he' : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+2))=
              val 10 (W 10 s) := by
            simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using he
          exact regular_return_of_two_predecessor_gap_empty r h s hr he'
            (regular_two_predecessor_gap_empty r h s hr hs he')

theorem regular_return_two_predecessor_charge (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    6*r+14≤5*s := by
  by_cases hsmall : m<16
  · have he' : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s) := by
      simpa only [PaperX07Predecessors.decimal_orbit_eq] using he
    exact False.elim (early_no_return m r s hm hsmall hr hs he')
  · apply regular_late_return_two_predecessor_charge r (m-16) s hr hs
    simpa only [show 16+(m-16)=m by omega] using he

theorem integer_return_two_predecessor_charge (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 6*r+14≤5*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_two_predecessor_charge r m s hr hm hs he

theorem alltime_fixed_shift_two_predecessor_charge (r c : Nat) (hr : 20≤r)
    (hc : 5*c<r+14) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have hg := integer_return_two_predecessor_charge r m (r+c) hr hm (by omega) he
  omega

#print axioms regular_two_predecessor_gap_empty
#print axioms regular_model_return_two_predecessor_prefix
#print axioms outer_two_two_predecessor_potentials
#print axioms regular_return_of_two_predecessor_gap_empty
#print axioms regular_late_return_two_predecessor_charge
#print axioms regular_return_two_predecessor_charge
#print axioms integer_return_two_predecessor_charge
#print axioms alltime_fixed_shift_two_predecessor_charge
end X07AdaptiveZeros

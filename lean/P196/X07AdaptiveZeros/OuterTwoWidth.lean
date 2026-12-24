import P196.X07AdaptiveZeros.OuterTwoActual
import P196.X07AdaptiveZeros.InitialCarry

/-! The existing live-gap accounting with the exact two-column prefix
potential. The target's second pair column is retained, and the imported
physical prefix projection supplies each actual inner carry. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

def twoWidthPotential (q : Nat → Nat) (p : Nat×Nat) : Nat :=
  liveBoundaryPotential q p+2*outerTwoPotential (q 0) (q 1)

def twoGapWidthPotential (q : Nat → Nat) (L lo hi t : Nat) : Nat :=
  twoWidthPotential (iterPairs q L t).2 (gapBounds q L lo hi t)

theorem two_gap_width_charge_step (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hL : 2≤L) (hlo : 1≤p.1) (hhi : p.2<L)
    (hr : Band q p.1 p.2 0) :
    4*gapLength p+twoWidthPotential (nextColumns q L) (gapStep q L p)≤
      4*gapLength (gapStep q L p)+twoWidthPotential q p+10*carry q L := by
  have hf := live_gap_potential_step q L p ha hlo hhi hr
  have ho := outer_two_actual_potential_step q L ha hL
  unfold twoWidthPotential
  omega

theorem two_gap_width_charge_trajectory (q : Nat → Nat) (L lo hi t : Nat)
    (ha : Admissible L q) (hL : 2≤L) (hlo : 1≤lo) (hhi : hi<L)
    (hr : Band q lo hi 0) :
    4*gapLength (lo,hi)+twoGapWidthPotential q L lo hi t+10*L≤
      4*gapLength (gapBounds q L lo hi t)+
        twoGapWidthPotential q L lo hi 0+10*(iterPairs q L t).1 := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
      have haCurrent := iterPairs_admissible q L t ha
      have hloCurrent := gapBounds_lower q L lo hi t
      have hhiCurrent := gapBounds_upper q L lo hi t
      have hwidthCurrent := PaperBandBudgets.iter_width q L t ha
      have hzeroCurrent := zero_gap_trajectory q L lo hi t ha (by omega) hr
      have hstep := two_gap_width_charge_step (iterPairs q L t).2
        (iterPairs q L t).1 (gapBounds q L lo hi t) haCurrent (by omega)
        (by omega) (by omega) hzeroCurrent
      have hwidthNext := PaperLowCenters.width_add_carry
        (iterPairs q L t).2 (iterPairs q L t).1 haCurrent
      change (iterPairs q L (t+1)).1=(iterPairs q L t).1+
        carry (iterPairs q L t).2 (iterPairs q L t).1 at hwidthNext
      change 4*gapLength (gapBounds q L lo hi t)+
          twoGapWidthPotential q L lo hi (t+1)≤
        4*gapLength (gapBounds q L lo hi (t+1))+
          twoGapWidthPotential q L lo hi t+
            10*carry (iterPairs q L t).2 (iterPairs q L t).1 at hstep
      omega

theorem regular_initial_two_width_charge (r : Nat) (hr : 20≤r) :
    twoGapWidthPotential (regularColumns r) (phaseWord 16 r).length 8 r 0=17 := by
  change (if 8<r then
      frontPotential (regularColumns r 7)+frontPotential (regularColumns r r)
    else 0)+2*outerTwoPotential (regularColumns r 0) (regularColumns r 1)=17
  obtain ⟨h0,h7,hR⟩ := regular_front_values r hr
  have h1 := regular_second_column r hr
  rw [if_pos (by omega),h0,h7,hR,h1]
  decide

theorem regular_late_return_two_width_charge (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    6*r+12≤5*s := by
  obtain ⟨hw,houter⟩ := regular_model_return_data r h s hr he
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_two_width_charge r hr
  have hempty : ¬ (regularGap r h).1<(regularGap r h).2 := by
    intro hgap
    exact regular_no_return_of_gap r h s hr hgap he
  have hgapLength : gapLength (regularGap r h)=0 := by
    unfold gapLength
    omega
  have hsecond := regular_model_return_second r h s hr he
  have hterminal : twoGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h=36 := by
    change liveBoundaryPotential
        (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        (regularGap r h)+
      2*outerTwoPotential ((iterPairs (regularColumns r)
        (phaseWord 16 r).length h).2 0)
        ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1)=36
    rw [liveBoundaryPotential,if_neg hempty,houter,hsecond]
    decide
  have hp := two_gap_width_charge_trajectory (regularColumns r)
    (phaseWord 16 r).length 8 r h (regular_admissible r) (by omega) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change 4*(r-8)+twoGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h+10*(phaseWord 16 r).length≤
    4*gapLength (regularGap r h)+twoGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
        10*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hgapLength,hterminal,hinit,hw] at hp
  omega

theorem regular_return_two_width_charge (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    6*r+12≤5*s := by
  by_cases hsmall : m<16
  · have he' : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s) := by
      simpa only [PaperX07Predecessors.decimal_orbit_eq] using he
    exact False.elim (early_no_return m r s hm hsmall hr hs he')
  · apply regular_late_return_two_width_charge r (m-16) s hr
    simpa only [show 16+(m-16)=m by omega] using he

theorem integer_return_two_width_charge (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 6*r+12≤5*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_two_width_charge r m s hr hm hs he

theorem alltime_fixed_shift_two_width_charge (r c : Nat) (hr : 20≤r)
    (hc : 5*c<r+12) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have hg := integer_return_two_width_charge r m (r+c) hr hm (by omega) he
  omega


#print axioms two_gap_width_charge_step
#print axioms two_gap_width_charge_trajectory
#print axioms regular_initial_two_width_charge
#print axioms regular_late_return_two_width_charge
#print axioms regular_return_two_width_charge
#print axioms integer_return_two_width_charge
#print axioms alltime_fixed_shift_two_width_charge
end X07AdaptiveZeros

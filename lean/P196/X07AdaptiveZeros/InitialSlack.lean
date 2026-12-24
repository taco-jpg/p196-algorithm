import P196.X07AdaptiveZeros.TargetWidthCharge
import P196.X07AdaptiveZeros.InitialCarry

/-! The actual first edge contributes four extra units of width-charge
slack. All subsequent edges reuse the established total live-gap law. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

theorem regular_first_target_slack (r : Nat) (hr : 20≤r) :
    4*gapLength (8,r)+targetGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 1+10*(phaseWord 16 r).length+4≤
    4*gapLength (regularGap r 1)+targetGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
      10*(iterPairs (regularColumns r) (phaseWord 16 r).length 1).1 := by
  let q := regularColumns r
  let L := (phaseWord 16 r).length
  have ha : Admissible L q := regular_admissible r
  have hlen : L=2*r+10 := phase16_length r (by omega)
  obtain ⟨_,hg,hout⟩ := regular_first_outer_transition r hr
  have hg' : carry q L=0 := hg
  have hout' : nextColumns q L 0=17 := hout
  have hf := live_gap_potential_step q L (8,r) ha (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  have hOld : liveBoundaryPotential q (8,r)=3 := by
    change (if 8<r then frontPotential (regularColumns r 7)+
      frontPotential (regularColumns r r) else 0)=3
    obtain ⟨_,h7,hR⟩ := regular_front_values r hr
    rw [if_pos (by omega),h7,hR]
    decide
  have hNew : targetGapWidthPotential q L 8 r 1=
      liveBoundaryPotential (nextColumns q L) (gapStep q L (8,r)) := by
    change liveBoundaryPotential (nextColumns q L) (gapStep q L (8,r))+
      2*targetOuterPotential (nextColumns q L 0)=_
    rw [hout']
    rfl
  have hWidth : (iterPairs q L 1).1=L := by
    change nextWidth q L=L
    simp only [nextWidth,hg',if_true]
  have hInit : targetGapWidthPotential q L 8 r 0=9 :=
    regular_initial_target_width_charge r hr
  change 4*gapLength (8,r)+targetGapWidthPotential q L 8 r 1+10*L+4≤
    4*gapLength (gapStep q L (8,r))+targetGapWidthPotential q L 8 r 0+
      10*(iterPairs q L 1).1
  rw [hNew,hWidth,hInit]
  rw [hOld,hg'] at hf
  omega

theorem regular_target_slack_trajectory (r h : Nat) (hr : 20≤r) (hh : 1≤h) :
    4*gapLength (8,r)+targetGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h+10*(phaseWord 16 r).length+4≤
    4*gapLength (regularGap r h)+targetGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
      10*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 := by
  induction h with
  | zero => omega
  | succ h ih =>
      by_cases hz : h=0
      · subst h
        exact regular_first_target_slack r hr
      · have ih' := ih (by omega)
        let q := regularColumns r
        let L := (phaseWord 16 r).length
        have ha : Admissible L q := regular_admissible r
        have hlen : L=2*r+10 := phase16_length r (by omega)
        have haCurrent := iterPairs_admissible q L h ha
        have hloCurrent := gapBounds_lower q L 8 r h
        have hhiCurrent := gapBounds_upper q L 8 r h
        have hwidthCurrent := PaperBandBudgets.iter_width q L h ha
        have hzeroCurrent := zero_gap_trajectory q L 8 r h ha (by omega)
          (fun i hi hj => phase16_zero_columns r i hr hi hj)
        have hstep := target_gap_width_charge_step (iterPairs q L h).2
          (iterPairs q L h).1 (gapBounds q L 8 r h) haCurrent
          (by omega) (by omega) hzeroCurrent
        have hwidthNext := PaperLowCenters.width_add_carry
          (iterPairs q L h).2 (iterPairs q L h).1 haCurrent
        change (iterPairs q L (h+1)).1=(iterPairs q L h).1+
          carry (iterPairs q L h).2 (iterPairs q L h).1 at hwidthNext
        change 4*gapLength (regularGap r h)+
            targetGapWidthPotential q L 8 r (h+1)≤
          4*gapLength (regularGap r (h+1))+targetGapWidthPotential q L 8 r h+
            10*carry (iterPairs q L h).2 (iterPairs q L h).1 at hstep
        change 4*gapLength (8,r)+targetGapWidthPotential q L 8 r (h+1)+10*L+4≤
          4*gapLength (regularGap r (h+1))+targetGapWidthPotential q L 8 r 0+
            10*(iterPairs q L (h+1)).1
        change 4*gapLength (8,r)+targetGapWidthPotential q L 8 r h+10*L+4≤
          4*gapLength (regularGap r h)+targetGapWidthPotential q L 8 r 0+
            10*(iterPairs q L h).1 at ih'
        omega

theorem regular_late_return_initial_slack (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    6*r+11≤5*s := by
  obtain ⟨hw,houter⟩ := regular_model_return_data r h s hr he
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_target_width_charge r hr
  have hempty : ¬(regularGap r h).1<(regularGap r h).2 := by
    intro hgap
    exact regular_no_return_of_gap r h s hr hgap he
  have hh : 1≤h := by
    by_cases hz : h=0
    · subst h
      change ¬(8<r) at hempty
      omega
    · omega
  have hgapLength : gapLength (regularGap r h)=0 := by unfold gapLength; omega
  have hterminal : targetGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h=18 := by
    change liveBoundaryPotential
        (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        (regularGap r h)+
      2*targetOuterPotential ((iterPairs (regularColumns r)
        (phaseWord 16 r).length h).2 0)=18
    rw [liveBoundaryPotential,if_neg hempty,houter]
    decide
  have hp := regular_target_slack_trajectory r h hr hh
  change 4*(r-8)+targetGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h+10*(phaseWord 16 r).length+4≤
    4*gapLength (regularGap r h)+targetGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
        10*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hgapLength,hterminal,hinit,hw] at hp
  omega

theorem regular_return_initial_slack (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    6*r+11≤5*s := by
  by_cases hsmall : m<16
  · have he' : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s) := by
      simpa only [PaperX07Predecessors.decimal_orbit_eq] using he
    exact False.elim (early_no_return m r s hm hsmall hr hs he')
  · apply regular_late_return_initial_slack r (m-16) s hr
    simpa only [show 16+(m-16)=m by omega] using he

theorem integer_return_initial_slack (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 6*r+11≤5*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_initial_slack r m s hr hm hs he

theorem alltime_fixed_shift_initial_slack (r c : Nat) (hr : 20≤r)
    (hc : 5*c<r+11) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have hg := integer_return_initial_slack r m (r+c) hr hm (by omega) he
  omega

#print axioms regular_first_target_slack
#print axioms regular_target_slack_trajectory
#print axioms regular_late_return_initial_slack
#print axioms regular_return_initial_slack
#print axioms integer_return_initial_slack
#print axioms alltime_fixed_shift_initial_slack
end X07AdaptiveZeros

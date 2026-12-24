import P196.X07AdaptiveZeros.PositiveReturnAncestor
import P196.X07AdaptiveZeros.FrontPairActualEntry

/-! Exact initial slack for the accepted fourteen-versus-thirty-four
live frontier budget. The first actual transition is imported unchanged.
Every possible actual inlet on the second transition gives the same
outer and two boundary windows. At time two the gap is [9,r), the width
is 2*r+11, and both frontier potentials are zero.

The resulting twenty units of slack are propagated using the already
proved total live step, then charged at the accepted positive ancestor.
This is a new initial credit for the (7,17) potential; the older
InitialSlack module concerns the separate four-versus-ten potential. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem second_left_ports (e : Nat) (he : e≤1) :
    frontPairStep 1 6 17 e=(6,14) := by
  have h : e=0 ∨ e=1 := by omega
  rcases h with rfl | rfl <;> decide

private theorem second_right_ports (e : Nat) (he : e≤1) :
    frontPairStep 1 11 7 e=(2,9) := by
  have h : e=0 ∨ e=1 := by omega
  rcases h with rfl | rfl <;> decide

private theorem second_potential_values :
    frontPairWidthPotential 8 6 14=0 ∧
      frontPairWidthPotential 8 2 9=0 := by decide

/-- Both steps belong to the same actual normalized trajectory. The
second step is forced independently of its two deeper carry bits. -/
theorem regular_two_step_front_pair_data (r : Nat) (hr : 20≤r) :
    regularGap r 2=(9,r) ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length 2).1=2*r+11 ∧
      ((iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 0,
        ((iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 8,
          (iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 7),
        ((iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 r,
          (iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 (r+1))) =
        (8,(6,14),(2,9)) := by
  let q := regularColumns r
  let L := (phaseWord 16 r).length
  let q1 := nextColumns q L
  let q2 := nextColumns q1 L
  have ha : Admissible L q := regular_admissible r
  have hlen : L=2*r+10 := phase16_length r (by omega)
  have hz : Band q 8 r 0 := by
    intro i hi hir
    exact phase16_zero_columns r i hr hi hir
  obtain ⟨_,hg0,_⟩ := regular_first_outer_transition r hr
  change carry q L=0 at hg0
  obtain ⟨_,h7old,hRold⟩ := regular_front_values r hr
  change q 7=3 at h7old
  change q r=5 at hRold
  have hentryLeft : carry q 8=0 := by
    have hb := carry_bounded q L ha.2.2.1 7 (by omega)
    have he := carry_pred q 8 (by decide)
    change carry q 8=(q 7+carry q 7)/10 at he
    rw [h7old] at he
    omega
  have hentryRight : carry q (L-r)=0 := by
    have hb := carry_bounded q L ha.2.2.1 (L-r-1) (by omega)
    have he := right_entry_carry q L r ha (by omega)
    rw [hRold] at he
    omega
  have hstep1 : gapStep q L (8,r)=(8,r) := by
    simp [gapStep,hg0,hentryLeft,hentryRight]
  have hgap1 : regularGap r 1=(8,r) := hstep1
  have hw1 : (iterPairs q L 1).1=L := by
    change nextWidth q L=L
    simp [nextWidth,hg0]
  have ha1 : Admissible L q1 := by
    have h := iterPairs_admissible q L 1 ha
    rw [hw1] at h
    exact h
  have hz1 : Band q1 8 r 0 := by
    have h := zero_gap_step q L (8,r) ha (by omega) hz
    rw [hstep1] at h
    exact h
  have hfirst := regular_actual_first_front_pair_state r hr
  change (q1 0,
    (q1 ((gapStep q L (8,r)).1-1),q1 ((gapStep q L (8,r)).1-2)),
    (q1 (gapStep q L (8,r)).2,q1 ((gapStep q L (8,r)).2+1))) =
      (17,(6,17),(11,7)) at hfirst
  rw [hstep1] at hfirst
  change (q1 0,(q1 7,q1 6),(q1 r,q1 (r+1)))=(17,(6,17),(11,7)) at hfirst
  have h0 : q1 0=17 := congrArg Prod.fst hfirst
  have h7 : q1 7=6 :=
    congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.1.1) hfirst
  have h6 : q1 6=17 :=
    congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.1.2) hfirst
  have hR : q1 r=11 :=
    congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.2.1) hfirst
  have hR1 : q1 (r+1)=7 :=
    congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.2.2) hfirst
  have hg1 : carry q1 L=1 := by
    have hb := carry_bounded q1 L ha1.2.2.1 (L-1) (by omega)
    have he := carry_top q1 L ha1
    rw [h0] at he
    omega
  have hstep2 : gapStep q1 L (8,r)=(9,r) := by
    simp [gapStep,hg1]
  have houter2 : q2 0=8 := by
    have he := next_overflow_zero q1 L ha1 hg1
    rw [h0] at he
    exact he
  have hleft2 : (q2 8,q2 7)=(6,14) := by
    have he := left_front_pair_transition q1 L 8 r ha1
      (by decide) (by omega) (by omega) hz1
    rw [hstep2,hg1] at he
    change (q2 8,q2 7)=frontPairStep 1 (q1 7) (q1 6) (carry q1 6) at he
    rw [h7,h6] at he
    exact Eq.trans he (second_left_ports _ (carry_bounded q1 L ha1.2.2.1 6 (by omega)))
  have hright2 : (q2 r,q2 (r+1))=(2,9) := by
    have he := right_front_pair_transition q1 L 8 r ha1
      (by decide) (by omega) (by omega) hz1
    rw [hstep2,hg1] at he
    change (q2 r,q2 (r+1))=
      frontPairStep 1 (q1 r) (q1 (r+1)) (carry q1 (L-r-2)) at he
    rw [hR,hR1] at he
    exact Eq.trans he
      (second_right_ports _ (carry_bounded q1 L ha1.2.2.1 (L-r-2) (by omega)))
  have hw2 : (iterPairs q L 2).1=L+1 := by
    change nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1=L+1
    rw [hw1]
    change nextWidth q1 L=L+1
    simp [nextWidth,hg1]
  have hq2 : (iterPairs q L 2).2=q2 := by
    change nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1=q2
    rw [hw1]
    rfl
  refine ⟨?_,?_,?_⟩
  · change gapStep (iterPairs q L 1).2 (iterPairs q L 1).1 (regularGap r 1)=(9,r)
    rw [hw1,hgap1]
    exact hstep2
  · change (iterPairs q L 2).1=2*r+11
    omega
  · change ((iterPairs q L 2).2 0,
      ((iterPairs q L 2).2 8,(iterPairs q L 2).2 7),
      ((iterPairs q L 2).2 r,(iterPairs q L 2).2 (r+1)))=(8,(6,14),(2,9))
    rw [hq2,houter2,hleft2,hright2]

theorem regular_second_front_pair_potential (r : Nat) (hr : 20≤r) :
    liveFrontPairGapPotential (regularColumns r) (phaseWord 16 r).length 8 r 2=0 := by
  obtain ⟨hgap,_,hstate⟩ := regular_two_step_front_pair_data r hr
  have h0 := congrArg Prod.fst hstate
  have h8 := congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.1.1) hstate
  have h7 := congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.1.2) hstate
  have hR := congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.2.1) hstate
  have hR1 := congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.2.2) hstate
  dsimp only at h0 h8 h7 hR hR1
  change liveFrontPairBoundaryPotential
    (iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 (regularGap r 2)=0
  rw [hgap]
  change (if 9<r then
    frontPairWidthPotential
      ((iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 0)
      ((iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 8)
      ((iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 7)+
    frontPairWidthPotential
      ((iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 0)
      ((iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 r)
      ((iterPairs (regularColumns r) (phaseWord 16 r).length 2).2 (r+1))
    else 0)=0
  simp only [if_pos (by omega : 9<r),h0,h8,h7,hR,hR1,
    second_potential_values.1,second_potential_values.2,Nat.add_zero]

/-- The initial credit is exactly twenty, not a terminal lower bound. -/
theorem regular_two_step_front_pair_slack (r : Nat) (hr : 20≤r) :
    14*gapLength (8,r)+liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 2+34*(phaseWord 16 r).length+20 =
    14*gapLength (regularGap r 2)+liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
      34*(iterPairs (regularColumns r) (phaseWord 16 r).length 2).1 := by
  obtain ⟨hgap,hw,_⟩ := regular_two_step_front_pair_data r hr
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_front_pair_potential r hr
  have hsecond := regular_second_front_pair_potential r hr
  rw [hgap,hw,hinit,hsecond,hlen]
  unfold gapLength
  dsimp only
  omega

/-- Only the established total live step is used after the exact
two-step base. Its singleton and empty-gap cases are reused unchanged. -/
theorem regular_front_pair_initial_slack_trajectory (r h : Nat)
    (hr : 20≤r) (hh : 2≤h) :
    14*gapLength (8,r)+liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h+34*(phaseWord 16 r).length+20 ≤
    14*gapLength (regularGap r h)+liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
      34*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 := by
  induction h with
  | zero => omega
  | succ h ih =>
      by_cases hone : h=1
      · subst h
        have hbase := regular_two_step_front_pair_slack r hr
        simp only [Nat.reduceAdd]
        omega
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
        have hstep := live_front_pair_potential_step
          (iterPairs q L h).2 (iterPairs q L h).1 (gapBounds q L 8 r h)
          haCurrent (by omega) (by omega) hzeroCurrent
        have hwidthNext := PaperLowCenters.width_add_carry
          (iterPairs q L h).2 (iterPairs q L h).1 haCurrent
        change (iterPairs q L (h+1)).1=(iterPairs q L h).1+
          carry (iterPairs q L h).2 (iterPairs q L h).1 at hwidthNext
        change 14*gapLength (regularGap r h)+liveFrontPairGapPotential q L 8 r (h+1)≤
          14*gapLength (regularGap r (h+1))+liveFrontPairGapPotential q L 8 r h+
            34*carry (iterPairs q L h).2 (iterPairs q L h).1 at hstep
        change 14*gapLength (8,r)+liveFrontPairGapPotential q L 8 r (h+1)+34*L+20≤
          14*gapLength (regularGap r (h+1))+liveFrontPairGapPotential q L 8 r 0+
            34*(iterPairs q L (h+1)).1
        change 14*gapLength (8,r)+liveFrontPairGapPotential q L 8 r h+34*L+20≤
          14*gapLength (regularGap r h)+liveFrontPairGapPotential q L 8 r 0+
            34*(iterPairs q L h).1 at ih'
        omega

/-- The terminal width and residual-gap bounds refer to the same
actual descendant; no return or positivity assumption is hidden here. -/
theorem regular_residual_gap_initial_slack_charge (r h s c k : Nat)
    (hr : 20≤r) (hh : 2≤h)
    (hwidth : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1≤2*s+c)
    (hgap : gapLength (regularGap r h)≤k) :
    41*r+124≤34*s+17*c+7*k := by
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_front_pair_potential r hr
  have hp := regular_front_pair_initial_slack_trajectory r h hr hh
  change 14*(r-8)+liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h+34*(phaseWord 16 r).length+20≤
    14*gapLength (regularGap r h)+liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
        34*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hinit] at hp
  omega

theorem regular_front_pair_initial_slack_of_empty_width_two (r h s : Nat)
    (hr : 20≤r) (hh : 2≤h)
    (hempty : ¬(regularGap r h).1<(regularGap r h).2)
    (hwidth : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2) :
    41*r+90≤34*s := by
  have hgap : gapLength (regularGap r h)≤0 := by unfold gapLength; omega
  have h := regular_residual_gap_initial_slack_charge r h s 2 0
    hr hh (by omega) hgap
  omega

/-- The pre-existing return-time theorem places both accepted ancestor
alternatives after the exact two-step prefix. No waiting premise is added. -/
theorem regular_return_front_pair_initial_slack_charge (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    41*r+90≤34*s := by
  obtain ⟨h,hchoice,hw,hempty⟩ := regular_return_empty_ancestor r m s hr hm hs he
  have heInt : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1) := by
    simpa only [W_value] using he
  have htime := return_time_bound r m s hr hm hs heInt
  have hh : 2≤h := by
    rcases hchoice with hthird | hfifth <;> omega
  exact regular_front_pair_initial_slack_of_empty_width_two r h s hr hh hempty hw

theorem integer_return_front_pair_initial_slack_charge (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 41*r+90≤34*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_front_pair_initial_slack_charge r m s hr hm hs he

theorem alltime_fixed_shift_front_pair_initial_slack_charge (r c : Nat) (hr : 20≤r)
    (hc : 34*c<7*r+90) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have hcharge := integer_return_front_pair_initial_slack_charge r m (r+c)
    hr hm (by omega) he
  omega

#print axioms regular_two_step_front_pair_data
#print axioms regular_second_front_pair_potential
#print axioms regular_two_step_front_pair_slack
#print axioms regular_front_pair_initial_slack_trajectory
#print axioms regular_residual_gap_initial_slack_charge
#print axioms regular_front_pair_initial_slack_of_empty_width_two
#print axioms regular_return_front_pair_initial_slack_charge
#print axioms integer_return_front_pair_initial_slack_charge
#print axioms alltime_fixed_shift_front_pair_initial_slack_charge
end X07AdaptiveZeros

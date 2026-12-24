import P196.X07AdaptiveZeros.FrontPairInitialSlack
import P196.X07AdaptiveZeros.CoupledRankAncestorReturn
import P196.X07AdaptiveZeros.CoupledSecondRankCaps

/-! Initial two-step credit for the conditional coupled clock budget.
The physical state is imported unchanged. Both relevant triple-potential
slices are the packed zero row, independent of the third coefficient.
The existing rank-data slices bound the two ranks by64 and77, hence
their adjusted potentials by65 and78. Their total at time2 is at most143,
leaving345 units of initial credit after the known gap loss1 and width
gain1. No rank graph or physical normalization is recomputed. All return consumers retain the old triple
budget and both complete coupled-rank checks as explicit hypotheses. -/
namespace X07AdaptiveZeros.CoupledRankBudget
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open CoupledRank FrontFourClock

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Packed zero rows; no bound on t is needed for this data identity. -/
theorem coupled_second_triple_zero (t : Nat) :
    frontTripleWidthPotential 8 6 14 t=0 ∧
      frontTripleWidthPotential 8 2 9 t=0 := by
  constructor
  · change 2*((0/7^t)%7)=0
    simp
  · change 2*((0/7^t)%7)=0
    simp

theorem coupled_second_clock_bound
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (b t v : Nat) (hb : b≤18) (ht : t≤18) (hv : v≤18) :
    clockPotential 8 b 6 14 t v≤65 ∧
      clockPotential 8 b 2 9 t v≤78 := by
  have hleft := (coupled_second_rank_bounds b t v ht).1
  have hright := (coupled_second_rank_bounds b t v ht).2
  have hz := coupled_second_triple_zero t
  have hclock : outerPotential 8=1 := by decide
  constructor
  · unfold clockPotential clockAdjusted rankPotential
    rw [hz.1,hclock]
    omega
  · unfold clockPotential clockAdjusted rankPotential
    rw [hz.2,hclock]
    omega

/-- The remaining actual coefficients are bounded by Admissible;
no deeper physical formula or independent inlet assumption is needed. -/
theorem regular_second_coupled_clock_potential_bound
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r : Nat) (hr : 20≤r) :
    liveFrontFourGapPotential clockPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 2≤143 := by
  obtain ⟨hgap,hw,hstate⟩ := regular_two_step_front_pair_data r hr
  let q2 := (iterPairs (regularColumns r) (phaseWord 16 r).length 2).2
  have ha2 : Admissible (2*r+11) q2 := by
    have h := CarryHistory.iterPairs_admissible (regularColumns r)
      (phaseWord 16 r).length 2 (regular_admissible r)
    rw [hw] at h
    exact h
  change (q2 0,(q2 8,q2 7),(q2 r,q2 (r+1)))=(8,(6,14),(2,9)) at hstate
  have h0 := congrArg Prod.fst hstate
  have h8 := congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.1.1) hstate
  have h7 := congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.1.2) hstate
  have hR := congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.2.1) hstate
  have hR1 := congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.2.2) hstate
  dsimp only at h0 h8 h7 hR hR1
  have hleft := (coupled_second_clock_bound hBase hLocal (q2 1) (q2 6) (q2 5)
    (ha2.2.2.1 1 (by omega)) (ha2.2.2.1 6 (by omega))
    (ha2.2.2.1 5 (by omega))).1
  have hright := (coupled_second_clock_bound hBase hLocal
    (q2 1) (q2 (r+2)) (q2 (r+3))
    (ha2.2.2.1 1 (by omega)) (ha2.2.2.1 (r+2) (by omega))
    (ha2.2.2.1 (r+3) (by omega))).2
  change liveFrontFourBoundaryPotential clockPotential q2 (regularGap r 2)≤143
  rw [hgap]
  change (if 9<r then
    clockPotential (q2 0) (q2 1) (q2 8) (q2 7) (q2 6) (q2 5)+
    clockPotential (q2 0) (q2 1) (q2 r) (q2 (r+1)) (q2 (r+2)) (q2 (r+3))
    else 0)≤143
  rw [if_pos (by omega),h0,h8,h7,hR,hR1]
  omega

theorem regular_two_step_coupled_clock_slack
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r : Nat) (hr : 20≤r) :
    183*(2*gapLength (8,r))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 2+
      850*(phaseWord 16 r).length+345 ≤
    183*(2*gapLength (regularGap r 2))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 0+
      850*(iterPairs (regularColumns r) (phaseWord 16 r).length 2).1 := by
  obtain ⟨hgap,hw,_⟩ := regular_two_step_front_pair_data r hr
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_coupled_clock_potential r hr
  have hsecond := regular_second_coupled_clock_potential_bound hBase hLocal r hr
  have harith :
      183*(2*gapLength (8,r))+143+850*(phaseWord 16 r).length+345 ≤
      183*(2*gapLength (regularGap r 2))+liveFrontFourGapPotential clockPotential
        (regularColumns r) (phaseWord 16 r).length 8 r 0+
        850*(iterPairs (regularColumns r) (phaseWord 16 r).length 2).1 := by
    rw [hgap,hw,hinit,hlen]
    unfold gapLength
    dsimp only
    omega
  omega

/-- Propagate the credit using the accepted total live step and actual
width law. Its singleton and empty-gap cases are reused unchanged. -/
theorem regular_coupled_clock_initial_slack_trajectory
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r h : Nat) (hr : 20≤r) (hh : 2≤h) :
    183*(2*gapLength (8,r))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r h+
      850*(phaseWord 16 r).length+345 ≤
    183*(2*gapLength (regularGap r h))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 0+
      850*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 := by
  induction h with
  | zero => omega
  | succ h ih =>
      by_cases hone : h=1
      · subst h
        have hbase := regular_two_step_coupled_clock_slack hBase hLocal r hr
        simp only [Nat.reduceAdd]
        omega
      · have ih' := ih (by omega)
        let q := regularColumns r
        let L := (phaseWord 16 r).length
        have ha : Admissible L q := regular_admissible r
        have hlen : L=2*r+10 := phase16_length r (by omega)
        have haCurrent := CarryHistory.iterPairs_admissible q L h ha
        have hloCurrent := gapBounds_lower q L 8 r h
        have hhiCurrent := gapBounds_upper q L 8 r h
        have hwidthCurrent := PaperBandBudgets.iter_width q L h ha
        have hzeroCurrent := zero_gap_trajectory q L 8 r h ha (by omega)
          (fun i hi hj => phase16_zero_columns r i hr hi hj)
        have hstep := live_front_four_potential_step 183 425 clockPotential
          (coupled_rank_clock_budget hOld hBase hLocal)
          (iterPairs q L h).2 (iterPairs q L h).1 (gapBounds q L 8 r h)
          haCurrent (by omega) (by omega) hzeroCurrent
        have hwidthNext := PaperLowCenters.width_add_carry
          (iterPairs q L h).2 (iterPairs q L h).1 haCurrent
        change (iterPairs q L (h+1)).1=(iterPairs q L h).1+
          carry (iterPairs q L h).2 (iterPairs q L h).1 at hwidthNext
        change 183*(2*gapLength (regularGap r h))+
            liveFrontFourGapPotential clockPotential q L 8 r (h+1)≤
          183*(2*gapLength (regularGap r (h+1)))+
            liveFrontFourGapPotential clockPotential q L 8 r h+
              850*carry (iterPairs q L h).2 (iterPairs q L h).1 at hstep
        change 183*(2*gapLength (8,r))+
            liveFrontFourGapPotential clockPotential q L 8 r (h+1)+850*L+345≤
          183*(2*gapLength (regularGap r (h+1)))+
            liveFrontFourGapPotential clockPotential q L 8 r 0+
              850*(iterPairs q L (h+1)).1
        change 183*(2*gapLength (8,r))+
            liveFrontFourGapPotential clockPotential q L 8 r h+850*L+345≤
          183*(2*gapLength (regularGap r h))+
            liveFrontFourGapPotential clockPotential q L 8 r 0+
              850*(iterPairs q L h).1 at ih'
        omega

theorem regular_coupled_clock_residual_initial_slack_charge
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r h s c k : Nat) (hr : 20≤r) (hh : 2≤h)
    (hwidth : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1≤2*s+c)
    (hgap : gapLength (regularGap r h)≤k) :
    1033*r+2957≤850*s+425*c+183*k := by
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_coupled_clock_potential r hr
  have hp := regular_coupled_clock_initial_slack_trajectory hOld hBase hLocal r h hr hh
  change 183*(2*(r-8))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r h+
      850*(phaseWord 16 r).length+345≤
    183*(2*gapLength (regularGap r h))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 0+
      850*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hinit] at hp
  omega

theorem regular_coupled_clock_initial_slack_of_empty_ancestor
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r h s : Nat) (hr : 20≤r) (hh : 2≤h)
    (hempty : ¬(regularGap r h).1<(regularGap r h).2)
    (hwidth : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2) :
    1033*r+2107≤850*s := by
  have hgap : gapLength (regularGap r h)≤0 := by unfold gapLength; omega
  have h := regular_coupled_clock_residual_initial_slack_charge
    hOld hBase hLocal r h s 2 0 hr hh (by omega) hgap
  omega

/-- The existing ordinary return-time bound places both accepted
positive-ancestor alternatives after the two-step prefix. -/
theorem regular_return_coupled_clock_initial_slack
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    1033*r+2107≤850*s := by
  obtain ⟨h,hchoice,hw,hempty⟩ := regular_return_empty_ancestor r m s hr hm hs he
  have heInt : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1) := by
    simpa only [W_value] using he
  have htime := return_time_bound r m s hr hm hs heInt
  have hh : 2≤h := by
    rcases hchoice with hthird | hfifth <;> omega
  exact regular_coupled_clock_initial_slack_of_empty_ancestor
    hOld hBase hLocal r h s hr hh hempty hw

theorem integer_return_coupled_clock_initial_slack
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) :
    1033*r+2107≤850*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_coupled_clock_initial_slack hOld hBase hLocal r m s hr hm hs he

theorem alltime_fixed_shift_coupled_clock_initial_slack
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r c : Nat) (hr : 20≤r) (hc : 850*c<183*r+2107) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have h := integer_return_coupled_clock_initial_slack
    hOld hBase hLocal r m (r+c) hr hm (by omega) he
  omega

#print axioms coupled_second_triple_zero
#print axioms coupled_second_clock_bound
#print axioms regular_second_coupled_clock_potential_bound
#print axioms regular_two_step_coupled_clock_slack
#print axioms regular_coupled_clock_initial_slack_trajectory
#print axioms regular_coupled_clock_residual_initial_slack_charge
#print axioms regular_coupled_clock_initial_slack_of_empty_ancestor
#print axioms regular_return_coupled_clock_initial_slack
#print axioms integer_return_coupled_clock_initial_slack
#print axioms alltime_fixed_shift_coupled_clock_initial_slack
end X07AdaptiveZeros.CoupledRankBudget

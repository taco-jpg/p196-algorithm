import P196.X07AdaptiveZeros.CoupledSecondThird
import P196.X07AdaptiveZeros.CoupledInitialCredit
import P196.X07AdaptiveZeros.ExceptionalSeventhOrdinary

/-! Exact physical time2 third-front coefficients replace the former
uniform rank caps. Both saved rank values are1, so the total adjusted
potential is4 and the exact initial credit is484. The three finite
certificate premises remain explicit in every trajectory/return bound. -/
namespace X07AdaptiveZeros.CoupledRankBudget
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open CoupledRank FrontFourClock
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem exact_second_rank_bases :
    rankBase 8 6 14 11=1 ∧ rankBase 8 2 9 15=1 := by
  decide +kernel

theorem coupled_exact_second_rank_values (b v : Nat) :
    globalRank 8 6 14 11 b v=1 ∧ globalRank 8 2 9 15 b v=1 := by
  have hL := (coupled_second_rank_slices 11 (by decide)).1
  have hR := (coupled_second_rank_slices 15 (by decide)).2.2.1
  simp only [globalRank,hL,hR,local_rank_zero,Nat.add_zero,
    exact_second_rank_bases.1,exact_second_rank_bases.2,and_self]

theorem coupled_exact_second_clock_values (b v : Nat) :
    clockPotential 8 b 6 14 11 v=2 ∧
      clockPotential 8 b 2 9 15 v=2 := by
  have hL : rankPotential 8 b 6 14 11 v=1 := by
    simp only [rankPotential,(coupled_second_triple_zero 11).1,
      (coupled_exact_second_rank_values b v).1,Nat.mul_zero,Nat.zero_add]
  have hR : rankPotential 8 b 2 9 15 v=1 := by
    simp only [rankPotential,(coupled_second_triple_zero 15).2,
      (coupled_exact_second_rank_values b v).2,Nat.mul_zero,Nat.zero_add]
  exact ⟨clock_adjusted_initial rankPotential b 6 14 11 v hL,
    clock_adjusted_initial rankPotential b 2 9 15 v hR⟩

theorem regular_second_coupled_clock_potential_exact
    (r : Nat) (hr : 20≤r) :
    liveFrontFourGapPotential clockPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 2=4 := by
  obtain ⟨hgap,_,hstate⟩ := regular_two_step_front_pair_data r hr
  obtain ⟨h6,hR2⟩ := regular_two_step_third_front_values r hr
  let q2 := (iterPairs (regularColumns r) (phaseWord 16 r).length 2).2
  change q2 6=11 at h6
  change q2 (r+2)=15 at hR2
  change (q2 0,(q2 8,q2 7),(q2 r,q2 (r+1)))=(8,(6,14),(2,9)) at hstate
  have h0 := congrArg Prod.fst hstate
  have h8 := congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.1.1) hstate
  have h7 := congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.1.2) hstate
  have hR := congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.2.1) hstate
  have hR1 := congrArg (fun z : Nat×(Nat×Nat)×(Nat×Nat) => z.2.2.2) hstate
  dsimp only at h0 h8 h7 hR hR1
  change liveFrontFourBoundaryPotential clockPotential q2 (regularGap r 2)=4
  rw [hgap]
  change (if 9<r then
    clockPotential (q2 0) (q2 1) (q2 8) (q2 7) (q2 6) (q2 5)+
    clockPotential (q2 0) (q2 1) (q2 r) (q2 (r+1)) (q2 (r+2)) (q2 (r+3))
    else 0)=4
  rw [if_pos (by omega),h0,h8,h7,h6,hR,hR1,hR2,
    (coupled_exact_second_clock_values (q2 1) (q2 5)).1,
    (coupled_exact_second_clock_values (q2 1) (q2 (r+3))).2]

theorem regular_two_step_coupled_clock_exact_slack
    (r : Nat) (hr : 20≤r) :
    183*(2*gapLength (8,r))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 2+
      850*(phaseWord 16 r).length+484 =
    183*(2*gapLength (regularGap r 2))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 0+
      850*(iterPairs (regularColumns r) (phaseWord 16 r).length 2).1 := by
  obtain ⟨hgap,hw,_⟩ := regular_two_step_front_pair_data r hr
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_coupled_clock_potential r hr
  have hsecond := regular_second_coupled_clock_potential_exact r hr
  rw [hgap,hw,hinit,hsecond,hlen]
  unfold gapLength
  dsimp only
  omega

theorem regular_coupled_clock_exact_initial_slack_trajectory
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r h : Nat) (hr : 20≤r) (hh : 2≤h) :
    183*(2*gapLength (8,r))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r h+
      850*(phaseWord 16 r).length+484 ≤
    183*(2*gapLength (regularGap r h))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 0+
      850*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 := by
  apply regular_coupled_clock_credit_trajectory hOld hBase hLocal r h hr hh 484
  have he := regular_two_step_coupled_clock_exact_slack r hr
  omega

theorem regular_coupled_clock_residual_exact_initial_slack_charge
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r h s c k : Nat) (hr : 20≤r) (hh : 2≤h)
    (hwidth : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1≤2*s+c)
    (hgap : gapLength (regularGap r h)≤k) :
    1033*r+3026≤850*s+425*c+183*k := by
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_coupled_clock_potential r hr
  have hp := regular_coupled_clock_exact_initial_slack_trajectory hOld hBase hLocal r h hr hh
  change 183*(2*(r-8))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r h+
      850*(phaseWord 16 r).length+484≤
    183*(2*gapLength (regularGap r h))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 0+
      850*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hinit] at hp
  omega

theorem regular_coupled_clock_exact_initial_slack_of_empty_ancestor
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r h s : Nat) (hr : 20≤r) (hh : 2≤h)
    (hempty : ¬(regularGap r h).1<(regularGap r h).2)
    (hwidth : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2) :
    1033*r+2176≤850*s := by
  have hgap : gapLength (regularGap r h)≤0 := by unfold gapLength; omega
  have h := regular_coupled_clock_residual_exact_initial_slack_charge
    hOld hBase hLocal r h s 2 0 hr hh (by omega) hgap
  omega

/-- The existing ordinary return-time bound places both accepted
positive-ancestor alternatives after the two-step prefix. -/
theorem regular_return_coupled_clock_exact_initial_slack
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    1033*r+2176≤850*s := by
  obtain ⟨h,hchoice,hw,hempty⟩ := regular_return_empty_ancestor r m s hr hm hs he
  have heInt : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1) := by
    simpa only [W_value] using he
  have htime := return_time_bound r m s hr hm hs heInt
  have hh : 2≤h := by
    rcases hchoice with hthird | hfifth <;> omega
  exact regular_coupled_clock_exact_initial_slack_of_empty_ancestor
    hOld hBase hLocal r h s hr hh hempty hw

theorem integer_return_coupled_clock_exact_initial_slack
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) :
    1033*r+2176≤850*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_coupled_clock_exact_initial_slack hOld hBase hLocal r m s hr hm hs he

theorem alltime_fixed_shift_coupled_clock_exact_initial_slack
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r c : Nat) (hr : 20≤r) (hc : 850*c<183*r+2176) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have h := integer_return_coupled_clock_exact_initial_slack
    hOld hBase hLocal r m (r+c) hr hm (by omega) he
  omega

theorem regular_exceptional_seventh_coupled_exact_charge
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+7))=val 10 (W 10 s))
    (hzero : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+4)).2 0=2)
    (hone : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+4)).2 1=12)
    (hg7 : carry (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=1) :
    1033*r+2418≤850*s := by
  obtain ⟨hw,hgap⟩ :=
    regular_model_exceptional_seventh_overflow_gap r h s hr he hzero hone hg7
  have hh := regular_model_odd_width_after_two r h s hr hw
  have hcharge := regular_coupled_clock_residual_exact_initial_slack_charge
    hOld hBase hLocal r h s 1 1 hr hh (by omega) hgap
  omega

theorem regular_return_exceptional_seventh_coupled_exact_charge
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s))
    (hzero : (iterPairs (regularColumns r) (phaseWord 16 r).length (m-19)).2 0=2)
    (hone : (iterPairs (regularColumns r) (phaseWord 16 r).length (m-19)).2 1=12)
    (hg7 : carry (iterPairs (regularColumns r) (phaseWord 16 r).length (m-23)).2
      (iterPairs (regularColumns r) (phaseWord 16 r).length (m-23)).1=1) :
    1033*r+2418≤850*s := by
  have heInt : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1) := by
    simpa only [W_value] using he
  have htime := return_time_bound r m s hr hm hs heInt
  have hclock : 16+((m-23)+7)=m := by omega
  have hindex : (m-23)+4=m-19 := by omega
  apply regular_exceptional_seventh_coupled_exact_charge hOld hBase hLocal r (m-23) s hr
  · simpa only [hclock] using he
  · simpa only [hindex] using hzero
  · simpa only [hindex] using hone
  · exact hg7

#print axioms coupled_exact_second_rank_values
#print axioms coupled_exact_second_clock_values
#print axioms regular_second_coupled_clock_potential_exact
#print axioms regular_two_step_coupled_clock_exact_slack
#print axioms regular_coupled_clock_exact_initial_slack_trajectory
#print axioms regular_coupled_clock_residual_exact_initial_slack_charge
#print axioms regular_coupled_clock_exact_initial_slack_of_empty_ancestor
#print axioms regular_return_coupled_clock_exact_initial_slack
#print axioms integer_return_coupled_clock_exact_initial_slack
#print axioms alltime_fixed_shift_coupled_clock_exact_initial_slack
#print axioms regular_exceptional_seventh_coupled_exact_charge
#print axioms regular_return_exceptional_seventh_coupled_exact_charge
end X07AdaptiveZeros.CoupledRankBudget

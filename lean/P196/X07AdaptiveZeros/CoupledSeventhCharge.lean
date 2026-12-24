import P196.X07AdaptiveZeros.CoupledInitialSlack
import P196.X07AdaptiveZeros.ExceptionalSeventhOrdinary

/-! Combine the same actual seventh-predecessor width/gap conclusion
with the coupled initial-credit budget. The finite-budget premises and
both physical exceptional-branch hypotheses remain explicit. -/
namespace X07AdaptiveZeros.CoupledRankBudget
open DecimalDigits FoldedDecimal PaperBandBudgets
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open CoupledRank

set_option Elab.async false

theorem regular_exceptional_seventh_coupled_charge
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+7))=val 10 (W 10 s))
    (hzero : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+4)).2 0=2)
    (hone : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+4)).2 1=12)
    (hg7 : carry (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=1) :
    1033*r+2349≤850*s := by
  obtain ⟨hw,hgap⟩ :=
    regular_model_exceptional_seventh_overflow_gap r h s hr he hzero hone hg7
  have hh := regular_model_odd_width_after_two r h s hr hw
  have hcharge := regular_coupled_clock_residual_initial_slack_charge
    hOld hBase hLocal r h s 1 1 hr hh (by omega) hgap
  omega

theorem regular_return_exceptional_seventh_coupled_charge
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s))
    (hzero : (iterPairs (regularColumns r) (phaseWord 16 r).length (m-19)).2 0=2)
    (hone : (iterPairs (regularColumns r) (phaseWord 16 r).length (m-19)).2 1=12)
    (hg7 : carry (iterPairs (regularColumns r) (phaseWord 16 r).length (m-23)).2
      (iterPairs (regularColumns r) (phaseWord 16 r).length (m-23)).1=1) :
    1033*r+2349≤850*s := by
  have heInt : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1) := by
    simpa only [W_value] using he
  have htime := return_time_bound r m s hr hm hs heInt
  have hclock : 16+((m-23)+7)=m := by omega
  have hindex : (m-23)+4=m-19 := by omega
  apply regular_exceptional_seventh_coupled_charge hOld hBase hLocal r (m-23) s hr
  · simpa only [hclock] using he
  · simpa only [hindex] using hzero
  · simpa only [hindex] using hone
  · exact hg7

#print axioms regular_exceptional_seventh_coupled_charge
#print axioms regular_return_exceptional_seventh_coupled_charge
end X07AdaptiveZeros.CoupledRankBudget

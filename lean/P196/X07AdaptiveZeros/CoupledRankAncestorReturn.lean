import P196.X07AdaptiveZeros.PositiveReturnAncestor
import P196.X07AdaptiveZeros.CoupledRankBudget

/-! Conditional actual coupled-rank return restriction at the positive
ancestor of exact width2*s+2. The old triple budget and both complete
coupled-rank check predicates remain explicit. The existing generic
four-front live trajectory and initial total potential4 are reused. -/
namespace X07AdaptiveZeros.CoupledRankBudget
open DecimalDigits FoldedDecimal PaperBandBudgets OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open CoupledRank FrontFourClock

theorem clock_ancestor_arithmetic (r s : Nat) (hr : 8≤r)
    (h : 183*(2*(r-8))+850*(2*r+10)≤4+850*(2*s+2)) :
    1033*r+1934≤850*s := by omega

theorem regular_coupled_clock_charge_of_empty_ancestor
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r h s : Nat) (hr : 20≤r)
    (hempty : ¬(regularGap r h).1<(regularGap r h).2)
    (hw : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2) :
    1033*r+1934≤850*s := by
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_coupled_clock_potential r hr
  have hgapLength : gapLength (regularGap r h)=0 := by
    unfold gapLength
    omega
  have hterminal : liveFrontFourGapPotential clockPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h=0 := by
    change liveFrontFourBoundaryPotential clockPotential
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 (regularGap r h)=0
    exact if_neg hempty
  have hp := live_front_four_potential_trajectory 183 425 clockPotential
    (coupled_rank_clock_budget hOld hBase hLocal)
    (regularColumns r) (phaseWord 16 r).length 8 r h
    (regular_admissible r) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change 183*(2*(r-8))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r h+850*(phaseWord 16 r).length≤
    183*(2*gapLength (regularGap r h))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 0+
      850*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hgapLength,hterminal,hinit,hw,hlen] at hp
  apply clock_ancestor_arithmetic r s (by omega)
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hp

theorem regular_return_coupled_clock_ancestor_charge
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    1033*r+1934≤850*s := by
  obtain ⟨h,_,hw,hempty⟩ := regular_return_empty_ancestor r m s hr hm hs he
  exact regular_coupled_clock_charge_of_empty_ancestor hOld hBase hLocal
    r h s hr hempty hw

theorem integer_return_coupled_clock_ancestor_charge
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 1033*r+1934≤850*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_coupled_clock_ancestor_charge hOld hBase hLocal r m s hr hm hs he

theorem alltime_fixed_shift_coupled_clock_ancestor_charge
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r c : Nat) (hr : 20≤r) (hc : 850*c<183*r+1934) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have h := integer_return_coupled_clock_ancestor_charge hOld hBase hLocal
    r m (r+c) hr hm (by omega) he
  omega

#print axioms clock_ancestor_arithmetic
#print axioms regular_coupled_clock_charge_of_empty_ancestor
#print axioms regular_return_coupled_clock_ancestor_charge
#print axioms integer_return_coupled_clock_ancestor_charge
#print axioms alltime_fixed_shift_coupled_clock_ancestor_charge
end X07AdaptiveZeros.CoupledRankBudget

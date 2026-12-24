import P196.X07AdaptiveZeros.CoupledExactInitialSlack
import P196.X07AdaptiveZeros.FrontTripleReturn
import P196.X07AdaptiveZeros.CoupledRankCertificate

/-! Closed consumers of the complete triple and coupled-rank certificates.
The exact two-step physical potential supplies the stronger initial credit.
Each finite premise is supplied by its checked source theorem. The module
requires all imported certificates to pass their complete official gate;
its source checkpoint alone does not establish either finite predicate. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal Agent120.Neutral PaperRegularFamily

theorem regular_return_certified_coupled_charge (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    1033*r+2176≤850*s := by
  exact CoupledRankBudget.regular_return_coupled_clock_exact_initial_slack
    front_triple_concrete_budget CoupledRank.base_checks CoupledRank.local_checks
    r m s hr hm hs he

theorem integer_return_certified_coupled_charge (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) :
    1033*r+2176≤850*s := by
  exact CoupledRankBudget.integer_return_coupled_clock_exact_initial_slack
    front_triple_concrete_budget CoupledRank.base_checks CoupledRank.local_checks
    r m s hr hm hs he

theorem alltime_fixed_shift_certified_coupled_charge (r c : Nat) (hr : 20≤r)
    (hc : 850*c<183*r+2176) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  exact CoupledRankBudget.alltime_fixed_shift_coupled_clock_exact_initial_slack
    front_triple_concrete_budget CoupledRank.base_checks CoupledRank.local_checks
    r c hr hc

#print axioms regular_return_certified_coupled_charge
#print axioms integer_return_certified_coupled_charge
#print axioms alltime_fixed_shift_certified_coupled_charge
end X07AdaptiveZeros

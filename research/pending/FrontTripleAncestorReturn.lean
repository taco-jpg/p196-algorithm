import P196.X07AdaptiveZeros.PositiveReturnAncestor
import P196.X07AdaptiveZeros.FrontTripleReturn

/-! The complete positive-ancestor witness improves the terminal width in
the established triple-frontier charge from2*s+3 to2*s+2. The old finite
triple budget remains an explicit hypothesis. No new finite enumeration,
frontier mechanism, or waiting-time hypothesis is used. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

theorem regular_front_triple_charge_of_empty_ancestor
    (hbudget : FrontTripleBudget frontTripleWidthPotential)
    (r h s : Nat) (hr : 20≤r)
    (hempty : ¬(regularGap r h).1<(regularGap r h).2)
    (hw : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2) :
    17*r+32≤14*s := by
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_front_triple_potential r hr
  have hgapLength : gapLength (regularGap r h)=0 := by
    unfold gapLength
    omega
  have hterminal : liveFrontTripleGapPotential frontTripleWidthPotential
      (regularColumns r) (phaseWord 16 r).length 8 r h=0 := by
    change liveFrontTripleBoundaryPotential frontTripleWidthPotential
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 (regularGap r h)=0
    exact if_neg hempty
  have hp := live_front_triple_potential_trajectory frontTripleWidthPotential hbudget
    (regularColumns r) (phaseWord 16 r).length 8 r h
    (regular_admissible r) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change 6*(r-8)+liveFrontTripleGapPotential frontTripleWidthPotential
      (regularColumns r) (phaseWord 16 r).length 8 r h+14*(phaseWord 16 r).length≤
    6*gapLength (regularGap r h)+liveFrontTripleGapPotential frontTripleWidthPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 0+
      14*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hgapLength,hterminal,hinit,hw] at hp
  omega

theorem regular_return_front_triple_ancestor_charge
    (hbudget : FrontTripleBudget frontTripleWidthPotential)
    (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    17*r+32≤14*s := by
  obtain ⟨h,_,hw,hempty⟩ := regular_return_empty_ancestor r m s hr hm hs he
  exact regular_front_triple_charge_of_empty_ancestor hbudget r h s hr hempty hw

theorem integer_return_front_triple_ancestor_charge
    (hbudget : FrontTripleBudget frontTripleWidthPotential)
    (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 17*r+32≤14*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_front_triple_ancestor_charge hbudget r m s hr hm hs he

theorem alltime_fixed_shift_front_triple_ancestor_charge
    (hbudget : FrontTripleBudget frontTripleWidthPotential)
    (r c : Nat) (hr : 20≤r) (hc : 14*c<3*r+32) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have h := integer_return_front_triple_ancestor_charge hbudget r m (r+c)
    hr hm (by omega) he
  omega

#print axioms regular_front_triple_charge_of_empty_ancestor
#print axioms regular_return_front_triple_ancestor_charge
#print axioms integer_return_front_triple_ancestor_charge
#print axioms alltime_fixed_shift_front_triple_ancestor_charge
end X07AdaptiveZeros

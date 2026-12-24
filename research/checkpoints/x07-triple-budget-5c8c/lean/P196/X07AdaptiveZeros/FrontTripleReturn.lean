import P196.X07AdaptiveZeros.FrontTripleLive
import P196.X07AdaptiveZeros.FrontTriplePotential
import P196.X07AdaptiveZeros.FrontPairActualEntry
import P196.X07AdaptiveZeros.PredecessorCharge

/-! Ordinary regular-family return restriction from the exact three-cell
budget. Canonical phase16 data, the actual predecessor shape, and all
early-time exclusions are reused from established modules. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

theorem front_triple_concrete_budget : FrontTripleBudget frontTripleWidthPotential := by
  exact front_triple_width_potential_step

theorem regular_initial_front_triple_potential (r : Nat) (hr : 20≤r) :
    liveFrontTripleGapPotential frontTripleWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0=0 := by
  change (if 8<r then
    frontTripleWidthPotential (regularColumns r 0) (regularColumns r 7)
      (regularColumns r 6) (regularColumns r 5)+
    frontTripleWidthPotential (regularColumns r 0) (regularColumns r r)
      (regularColumns r (r+1)) (regularColumns r (r+2)) else 0)=0
  obtain ⟨h0,h7,hR⟩ := regular_front_values r hr
  obtain ⟨h6,hR1⟩ := regular_far_front_values r hr
  obtain ⟨h5,hR2⟩ := regular_front_pair_carry_columns r hr
  rw [if_pos (by omega),h0,h7,hR,h6,hR1,h5,hR2,
    front_triple_width_initial_values.1,front_triple_width_initial_values.2]

theorem regular_return_front_triple_of_predecessor_empty (r h s : Nat)
    (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+1))=val 10 (W 10 s))
    (hempty : ¬(regularGap r h).1<(regularGap r h).2) :
    17*r+25≤14*s := by
  obtain ⟨_,_,hw⟩ := regular_model_return_predecessor_prefix r h s hr he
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
  have hp := live_front_triple_potential_trajectory frontTripleWidthPotential
    front_triple_concrete_budget (regularColumns r) (phaseWord 16 r).length 8 r h
    (regular_admissible r) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change 6*(r-8)+liveFrontTripleGapPotential frontTripleWidthPotential
      (regularColumns r) (phaseWord 16 r).length 8 r h+14*(phaseWord 16 r).length≤
    6*gapLength (regularGap r h)+liveFrontTripleGapPotential frontTripleWidthPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 0+
      14*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hgapLength,hterminal,hinit,hw] at hp
  omega

theorem regular_late_return_front_triple_charge (r h s : Nat)
    (hr : 20≤r) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    17*r+25≤14*s := by
  cases h with
  | zero =>
      have hgap : (regularGap r 0).1<(regularGap r 0).2 := by
        change 8<r
        omega
      exact False.elim (regular_no_return_of_gap r 0 s hr hgap he)
  | succ h =>
      exact regular_return_front_triple_of_predecessor_empty r h s hr he
        (regular_predecessor_gap_empty r h s hr hs he)

theorem regular_return_front_triple_charge (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    17*r+25≤14*s := by
  by_cases hsmall : m<16
  · have he' : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s) := by
      simpa only [PaperX07Predecessors.decimal_orbit_eq] using he
    exact False.elim (early_no_return m r s hm hsmall hr hs he')
  · apply regular_late_return_front_triple_charge r (m-16) s hr hs
    simpa only [show 16+(m-16)=m by omega] using he

theorem integer_return_front_triple_charge (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 17*r+25≤14*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_front_triple_charge r m s hr hm hs he

theorem alltime_fixed_shift_front_triple_charge (r c : Nat) (hr : 20≤r)
    (hc : 14*c<3*r+25) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have hg := integer_return_front_triple_charge r m (r+c) hr hm (by omega) he
  omega

#print axioms front_triple_concrete_budget
#print axioms regular_initial_front_triple_potential
#print axioms regular_return_front_triple_of_predecessor_empty
#print axioms regular_late_return_front_triple_charge
#print axioms regular_return_front_triple_charge
#print axioms integer_return_front_triple_charge
#print axioms alltime_fixed_shift_front_triple_charge
end X07AdaptiveZeros

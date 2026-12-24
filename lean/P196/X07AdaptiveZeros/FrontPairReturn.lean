import P196.X07AdaptiveZeros.FrontPairLive
import P196.X07AdaptiveZeros.FrontPairInitial
import P196.X07AdaptiveZeros.PredecessorCharge

/-! The coherent two-cell frontier budget on actual regular-family returns.
Immediate-predecessor positivity is imported from the established decoder
consumer; no predecessor assumptions or gap-survival guard remain. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets
open OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

theorem regular_initial_front_pair_potential (r : Nat) (hr : 20≤r) :
    liveFrontPairGapPotential (regularColumns r) (phaseWord 16 r).length 8 r 0=0 := by
  change (if 8<r then
    frontPairWidthPotential (regularColumns r 0) (regularColumns r 7) (regularColumns r 6)+
      frontPairWidthPotential (regularColumns r 0) (regularColumns r r) (regularColumns r (r+1))
    else 0)=0
  obtain ⟨h0,h7,hR⟩ := regular_front_values r hr
  obtain ⟨h6,hR1⟩ := regular_far_front_values r hr
  rw [if_pos (by omega),h0,h7,hR,h6,hR1,
    front_pair_width_initial_values.1,front_pair_width_initial_values.2]

theorem regular_return_front_pair_of_predecessor_empty (r h s : Nat)
    (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+1))=val 10 (W 10 s))
    (hempty : ¬(regularGap r h).1<(regularGap r h).2) :
    41*r+63≤34*s := by
  obtain ⟨_,_,hw⟩ := regular_model_return_predecessor_prefix r h s hr he
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_front_pair_potential r hr
  have hgapLength : gapLength (regularGap r h)=0 := by
    unfold gapLength
    omega
  have hterminal : liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h=0 := by
    change liveFrontPairBoundaryPotential
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 (regularGap r h)=0
    exact if_neg hempty
  have hp := live_front_pair_potential_trajectory (regularColumns r)
    (phaseWord 16 r).length 8 r h (regular_admissible r) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change 14*(r-8)+liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h+34*(phaseWord 16 r).length≤
    14*gapLength (regularGap r h)+liveFrontPairGapPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
        34*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hgapLength,hterminal,hinit,hw] at hp
  omega

theorem regular_late_return_front_pair_charge (r h s : Nat)
    (hr : 20≤r) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    41*r+63≤34*s := by
  cases h with
  | zero =>
      have hgap : (regularGap r 0).1<(regularGap r 0).2 := by
        change 8<r
        omega
      exact False.elim (regular_no_return_of_gap r 0 s hr hgap he)
  | succ h =>
      exact regular_return_front_pair_of_predecessor_empty r h s hr he
        (regular_predecessor_gap_empty r h s hr hs he)

theorem regular_return_front_pair_charge (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    41*r+63≤34*s := by
  by_cases hsmall : m<16
  · have he' : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s) := by
      simpa only [PaperX07Predecessors.decimal_orbit_eq] using he
    exact False.elim (early_no_return m r s hm hsmall hr hs he')
  · apply regular_late_return_front_pair_charge r (m-16) s hr hs
    simpa only [show 16+(m-16)=m by omega] using he

theorem integer_return_front_pair_charge (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 41*r+63≤34*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_front_pair_charge r m s hr hm hs he

theorem alltime_fixed_shift_front_pair_charge (r c : Nat) (hr : 20≤r)
    (hc : 34*c<7*r+63) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have hg := integer_return_front_pair_charge r m (r+c) hr hm (by omega) he
  omega

#print axioms regular_initial_front_pair_potential
#print axioms regular_return_front_pair_of_predecessor_empty
#print axioms regular_late_return_front_pair_charge
#print axioms regular_return_front_pair_charge
#print axioms integer_return_front_pair_charge
#print axioms alltime_fixed_shift_front_pair_charge
end X07AdaptiveZeros

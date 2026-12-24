import P196.X07AdaptiveZeros.OuterTwoTerminal
import P196.X07AdaptiveZeros.RegularPredecessor

/-! The actual regular-target predecessor is positive in every paired
column. Reusing the established canonical zero-gap representation removes
the remaining hypothesis of the terminal width-charge refinement. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

theorem regular_predecessor_gap_empty (r h s : Nat) (hr : 20≤r) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+1))=val 10 (W 10 s)) :
    ¬(regularGap r h).1<(regularGap r h).2 := by
  obtain ⟨d,L,hc,hL,hzero⟩ := regular_gap_representation r h hr
  have hstep : Lychrel196.step
      (Lychrel196.orbit (val 10 (W 10 r)) (16+h))=val 10 (W 10 s) := by
    change Lychrel196.orbit (val 10 (W 10 r)) ((16+h)+1)=val 10 (W 10 s)
    simpa only [Nat.add_assoc] using he
  have hpositive := regular_predecessor_columns_positive _ L s d hc hs hstep
  intro hgap
  have hhi := gapBounds_upper (regularColumns r) (phaseWord 16 r).length 8 r h
  change (regularGap r h).2≤r at hhi
  have hz := hzero (regularGap r h).1 (Nat.le_refl _) hgap
  have hp := hpositive (regularGap r h).1 (by omega)
  omega

theorem regular_late_return_predecessor_charge (r h s : Nat)
    (hr : 20≤r) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    6*r+13≤5*s := by
  cases h with
  | zero =>
      have hgap : (regularGap r 0).1<(regularGap r 0).2 := by
        change 8<r
        omega
      exact False.elim (regular_no_return_of_gap r 0 s hr hgap he)
  | succ h =>
      exact regular_return_of_predecessor_gap_empty r h s hr he
        (regular_predecessor_gap_empty r h s hr hs he)

theorem regular_return_predecessor_charge (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    6*r+13≤5*s := by
  by_cases hsmall : m<16
  · have he' : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s) := by
      simpa only [PaperX07Predecessors.decimal_orbit_eq] using he
    exact False.elim (early_no_return m r s hm hsmall hr hs he')
  · apply regular_late_return_predecessor_charge r (m-16) s hr hs
    simpa only [show 16+(m-16)=m by omega] using he

theorem integer_return_predecessor_charge (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 6*r+13≤5*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_predecessor_charge r m s hr hm hs he

theorem alltime_fixed_shift_predecessor_charge (r c : Nat) (hr : 20≤r)
    (hc : 5*c<r+13) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have hg := integer_return_predecessor_charge r m (r+c) hr hm (by omega) he
  omega

#print axioms regular_predecessor_gap_empty
#print axioms regular_late_return_predecessor_charge
#print axioms regular_return_predecessor_charge
#print axioms integer_return_predecessor_charge
#print axioms alltime_fixed_shift_predecessor_charge
end X07AdaptiveZeros

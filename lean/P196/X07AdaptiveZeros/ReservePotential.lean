import P196.X07AdaptiveZeros.TemporalPotential
import P196.X07AdaptiveZeros.PhasePotential

/-! Bootstrap of the physical two-neighbor potential, followed by its X07
ordinary-orbit application. No source span premise is assumed indefinitely:
the stated finite reserve proves it for every preceding row. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

theorem zero_gap_potential_reserve (q : Nat → Nat) (L lo hi h : Nat)
    (ha : Admissible L q) (hlo : 1≤lo) (hhi : hi<L)
    (hr : Band q lo hi 0)
    (hreserve : 4*lo+3*h+gapPotential q L lo hi 0+
      outerPotential (q 0)+5≤4*hi) :
    ∀ t, t≤h → (gapBounds q L lo hi t).1+2≤(gapBounds q L lo hi t).2 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro ht
      have hp := gap_potential_trajectory q L lo hi t ha hlo hhi hr (by
        intro j hj
        exact ih j hj (by omega))
      have hw := DecimalWidthGrowth.width_upper_potential q L t ha
      omega

/-- The terminal row may contain a single surviving zero. The extra two
units ensure that every earlier row still has the two cells needed by the
actual front update, so the singleton exception is never bypassed. -/
theorem zero_gap_nonempty_potential (q : Nat → Nat) (L lo hi h : Nat)
    (ha : Admissible L q) (hlo : 1≤lo) (hhi : hi<L)
    (hr : Band q lo hi 0)
    (hreserve : 4*lo+3*h+gapPotential q L lo hi 0+
      outerPotential (q 0)+2≤4*hi) :
    (gapBounds q L lo hi h).1<(gapBounds q L lo hi h).2 := by
  have hspan (j : Nat) (hj : j<h) :
      (gapBounds q L lo hi j).1+2≤(gapBounds q L lo hi j).2 :=
    zero_gap_potential_reserve q L lo hi j ha hlo hhi hr (by omega) j (Nat.le_refl _)
  have hp := gap_potential_trajectory q L lo hi h ha hlo hhi hr hspan
  have hw := DecimalWidthGrowth.width_upper_potential q L h ha
  omega

theorem regular_gap_nonempty_potential (r h : Nat) (hr : 20≤r)
    (hreserve : 3*h+38≤4*r) : (regularGap r h).1<(regularGap r h).2 := by
  have hlen := phase16_length r (by omega)
  have hp0 : gapPotential (regularColumns r) (phaseWord 16 r).length 8 r 0+
      outerPotential (regularColumns r 0)=4 := by
    change frontPotential (regularColumns r 7)+frontPotential (regularColumns r r)+
      outerPotential (regularColumns r 0)=4
    have hp := regular_initial_potential r hr
    omega
  exact zero_gap_nonempty_potential (regularColumns r) (phaseWord 16 r).length 8 r h
    (regular_admissible r) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj) (by omega)

theorem regular_no_return_potential (r h s : Nat) (hr : 20≤r)
    (hreserve : 3*h+38≤4*r) :
    Lychrel196.orbit (val 10 (W 10 r)) (16+h)≠val 10 (W 10 s) :=
  regular_no_return_of_gap r h s hr (regular_gap_nonempty_potential r h hr hreserve)

theorem integer_no_return_potential (r h s : Nat) (hr : 20≤r)
    (hreserve : 3*h+38≤4*r) :
    Lychrel196.orbit (11*10^r*(10^(r+2)-1)) (16+h)≠
      11*10^s*(10^(s+2)-1) := by
  rw [←W_value r,←W_value s]
  exact regular_no_return_potential r h s hr hreserve

theorem return_time_potential (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 4*r<3*(m-16)+38 := by
  by_cases hsmall : m<16
  · have he' : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s) := by
      simpa only [←W_value r,←W_value s,
        PaperX07Predecessors.decimal_orbit_eq] using he
    exact False.elim (early_no_return m r s hm hsmall hr hs he')
  · have hn : ¬3*(m-16)+38≤4*r := by
      intro hbound
      have hneq := integer_no_return_potential r (m-16) s hr hbound
      apply hneq
      simpa only [show 16+(m-16)=m by omega] using he
    omega

#print axioms zero_gap_potential_reserve
#print axioms zero_gap_nonempty_potential
#print axioms regular_gap_nonempty_potential
#print axioms regular_no_return_potential
#print axioms integer_no_return_potential
#print axioms return_time_potential
end X07AdaptiveZeros

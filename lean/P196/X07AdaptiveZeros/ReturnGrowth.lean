import P196.X07AdaptiveZeros.ReservePotential

/-! Variable-time restrictions on the target X07 parameter. The existing
lower width potential is combined with the new zero-neighbor reserve.
The terminal lower potential is retained: this exposes the telescoping
inequality already proved internally by DecimalWidthGrowth.width_lower_potential,
using the same established one-step law without changing the foundations.
All times remain ordinary decimal additions; no fixed return clock is
assumed. Larger target parameters remain outside the exclusion. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open DecimalWidthGrowth

/-- The terminal-aware form of the existing lower-width accounting. This
is the internal induction of `DecimalWidthGrowth.width_lower_potential`,
retaining its nonnegative terminal term for the target-family comparison. -/
theorem width_lower_terminal_potential (q : Nat → Nat) (L K : Nat)
    (ha : Admissible L q) :
    lowerPotential ((iterPairs q L K).2 0)+K+4*L≤
      lowerPotential (q 0)+4*(iterPairs q L K).1 := by
  induction K with
  | zero => simp [iterPairs]
  | succ k ih =>
      have hs := lower_potential_step (iterPairs q L k).2
        (iterPairs q L k).1 (iterPairs_admissible q L k ha)
      simp only [iterPairs]
      omega

theorem regular_target_outer (s : Nat) (hs : 2≤s) :
    digitAt (pairs (W 10 s)) 0=1 := by
  have hp := pairs_W 10 (s-2) (by omega)
  rw [show s-2+2=s by omega] at hp
  rw [hp]
  rfl

theorem regular_width_lower (r h : Nat) (hr : 20≤r) :
    ∃ d L, DecimalDigits.Canonical
      (Lychrel196.orbit (val 10 (W 10 r)) (16+h)) d L ∧
      lowerPotential (DecimalDigits.columnSum d L 0)+h+8*r+39≤4*L := by
  let D := phaseWord 16 r
  have hlen : D.length=2*r+10 := phase16_length r (by omega)
  have hcan : DecimalDigits.Canonical (val 10 D) (digitAt D) D.length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical 16 r (by omega))
  have hrep : ∀ i, i<D.length →
      DecimalDigits.columnSum (digitAt D) D.length i=regularColumns r i := by
    intro i hi
    simpa only [regularColumns,Agent422DecimalCompatibility.columnSum_eq] using
      columnSum_list D i hi
  obtain ⟨d,hc,hfinal⟩ := iterPairs_representation (val 10 D) (digitAt D)
    (regularColumns r) D.length h hcan hrep
  have hw := width_lower_terminal_potential (regularColumns r)
    D.length h (regular_admissible r)
  rw [(regular_front_values r hr).1,←hfinal 0 hc.1] at hw
  change lowerPotential (DecimalDigits.columnSum d
      (iterPairs (regularColumns r) D.length h).1 0)+h+4*D.length≤
    1+4*(iterPairs (regularColumns r) D.length h).1 at hw
  have hnum : Lychrel196.orbit (val 10 D) h=
      Lychrel196.orbit (val 10 (W 10 r)) (16+h) := by
    simp only [PaperX07Predecessors.decimal_orbit_eq]
    rw [orbit_add,sixteen_step_table r 16 hr (by omega)]
  rw [hnum] at hc
  exact ⟨d,_,hc,by omega⟩

theorem regular_return_width (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    h+8*r+27≤8*s := by
  obtain ⟨d,L,hc,hw⟩ := regular_width_lower r h hr
  rw [he] at hc
  have ht : Agent422BaseDigits.Canonical 10 (val 10 (W 10 s))
      (digitAt (W 10 s)) (W 10 s).length := by
    simpa only [phase_zero] using phase_actual_canonical 0 s (by omega)
  have hu := canonical_columns_unique _ d (digitAt (W 10 s)) L (W 10 s).length
    ((Agent422DecimalCompatibility.canonical_iff _ _ _).mpr hc) ht
  have hs := W_length s
  have hsTwo : 2≤s := by omega
  have hterminal : DecimalDigits.columnSum d L 0=1 := by
    have hz := (hu.2 0 hc.1).trans (columnSum_list (W 10 s) 0 ht.1)
    rw [regular_target_outer s hsTwo] at hz
    simpa only [Agent422DecimalCompatibility.columnSum_eq] using hz
  rw [hterminal] at hw
  change 4+h+8*r+39≤4*L at hw
  omega

theorem regular_return_parameter_growth (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    7*r+11≤6*s := by
  by_cases hsmall : m<16
  · have he' : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s) := by
      simpa only [PaperX07Predecessors.decimal_orbit_eq] using he
    exact False.elim (early_no_return m r s hm hsmall hr hs he')
  · have he' : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
        11*10^s*(10^(s+2)-1) := by
      simpa only [W_value] using he
    have ht := return_time_potential r m s hr hm hs he'
    have hw := regular_return_width r (m-16) s hr (by
      simpa only [show 16+(m-16)=m by omega] using he)
    omega

theorem integer_return_parameter_growth (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 7*r+11≤6*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_parameter_growth r m s hr hm hs he

/-- A single target shift is excluded at every positive ordinary time
under the displayed parameter condition. The time may depend on r. -/
theorem alltime_fixed_shift_exclusion (r c : Nat) (hr : 20≤r)
    (hc : 6*c<r+11) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have hg := integer_return_parameter_growth r m (r+c) hr hm (by omega) he
  omega

theorem no_unbounded_variable_time_fixed_shift (c : Nat) :
    ¬(∀ R, ∃ r m, R≤r ∧ 1≤m ∧
      Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
        11*10^(r+c)*(10^(r+c+2)-1)) := by
  intro hall
  obtain ⟨r,m,hr,hm,he⟩ := hall (max 20 (6*c))
  have h20 := Nat.le_max_left 20 (6*c)
  have h6 := Nat.le_max_right 20 (6*c)
  exact alltime_fixed_shift_exclusion r c (by omega) (by omega) m hm he

#print axioms width_lower_terminal_potential
#print axioms regular_target_outer
#print axioms regular_width_lower
#print axioms regular_return_width
#print axioms regular_return_parameter_growth
#print axioms integer_return_parameter_growth
#print axioms alltime_fixed_shift_exclusion
#print axioms no_unbounded_variable_time_fixed_shift
end X07AdaptiveZeros

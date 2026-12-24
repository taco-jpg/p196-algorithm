import P196.X07AdaptiveZeros.Application
import P196.PaperSharpReserves.Ordinary

/-! A quantitative X07 specialization of the already verified paired
zero-band reserve. The generic paired arithmetic is imported unchanged.
The new conclusion concerns the actual ordinary X07 landing integers. -/
namespace X07AdaptiveZeros

open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

theorem regular_no_return_fast_reserve (r h s : Nat) (hr : 20≤r)
    (hreserve : PaperSharpReserves.reserveFast h+9≤r) :
    Lychrel196.orbit (val 10 (W 10 r)) (16+h)≠val 10 (W 10 s) := by
  let D := phaseWord 16 r
  have hlen : D.length=2*r+10 := phase16_length r (by omega)
  have hcan : DecimalDigits.Canonical (val 10 D) (digitAt D) D.length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical 16 r (by omega))
  have hzero : PaperBandBudgets.Band
      (DecimalDigits.columnSum (digitAt D) D.length) 8 r 0 := by
    intro i hlo hii
    have he := columnSum_list D i (by omega)
    have hz := phase16_zero_columns r i hr hlo hii
    simpa only [Agent422DecimalCompatibility.columnSum_eq] using he.trans hz
  obtain ⟨e,l,k,hc,hbudget,hpos,hband,_⟩ :=
    PaperSharpReserves.ordinary_fast_reserve (val 10 D) (digitAt D)
      D.length 8 r 0 h hcan (by omega) hzero (by decide) (by omega)
  have hphase : P196.Agent3.iterPhase h 0=0 :=
    PaperBandBudgets.iterPhase_extreme h 0 (Or.inl rfl)
  rw [hphase] at hband
  have hnum : Lychrel196.orbit (val 10 D) h=
      Lychrel196.orbit (val 10 (W 10 r)) (16+h) := by
    simp only [PaperX07Predecessors.decimal_orbit_eq]
    rw [orbit_add,sixteen_step_table r 16 hr (by omega)]
  rw [hnum] at hc
  exact not_regular_of_internal_zero _ r s _ (8+l) e hc
    (by omega) (by omega) (by omega) (hband _ (Nat.le_refl _) hpos)

/-- Explicit integer form, with the exact natural-number ceiling.
The statement holds for every h meeting the parameter-dependent bound. -/
theorem integer_no_return_fast_reserve (r h s : Nat) (hr : 20≤r)
    (hreserve : (3*h+1)/2+9≤r) :
    Lychrel196.orbit (11*10^r*(10^(r+2)-1)) (16+h)≠
      11*10^s*(10^(s+2)-1) := by
  rw [←W_value r,←W_value s]
  exact regular_no_return_fast_reserve r h s hr hreserve

/-- A return at any positive ordinary time must pass the stronger
parameter-dependent collision bound. Small target parameters are retained
here only to reuse the existing early-time theorem without duplicating it. -/
theorem return_time_bound (r m s : Nat) (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) :
    r<(3*(m-16)+1)/2+9 := by
  by_cases hsmall : m<16
  · have he' : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s) := by
      simpa only [←W_value r,←W_value s,
        PaperX07Predecessors.decimal_orbit_eq] using he
    exact False.elim (early_no_return m r s hm hsmall hr hs he')
  · have hn : ¬(3*(m-16)+1)/2+9≤r := by
      intro hbound
      have hneq := integer_no_return_fast_reserve r (m-16) s hr hbound
      apply hneq
      simpa only [show 16+(m-16)=m by omega] using he
    omega

#print axioms regular_no_return_fast_reserve
#print axioms integer_no_return_fast_reserve
#print axioms return_time_bound
end X07AdaptiveZeros

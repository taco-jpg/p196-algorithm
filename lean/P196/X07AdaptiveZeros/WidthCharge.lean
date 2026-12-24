import P196.X07AdaptiveZeros.LivePotential
import P196.X07AdaptiveZeros.ReturnGrowth

/-! Direct charging of the live zero-gap reserve to actual width growth.
The gap potential vanishes on empty intervals, so the accounting includes
singleton consumption and every subsequent step. The terminal target
potential is retained when comparing with the regular X07 landing family. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets
open OverflowCarryNormalization CarryHistory DecimalWidthGrowth
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

def liveWidthPotential (q : Nat → Nat) (p : Nat×Nat) : Nat :=
  liveBoundaryPotential q p + 2*lowerPotential (q 0)

def liveGapWidthPotential (q : Nat → Nat) (L lo hi t : Nat) : Nat :=
  liveWidthPotential (iterPairs q L t).2 (gapBounds q L lo hi t)

/-- The existing lower-width law absorbs the constant charge in the live
front law, leaving ten units of charge per actual overflow. -/
theorem live_gap_width_charge_step (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hlo : 1≤p.1) (hhi : p.2<L)
    (hr : Band q p.1 p.2 0) :
    4*gapLength p+liveWidthPotential (nextColumns q L) (gapStep q L p)≤
      4*gapLength (gapStep q L p)+liveWidthPotential q p+10*carry q L := by
  have hf := live_gap_potential_step q L p ha hlo hhi hr
  have hl := lower_potential_step q L ha
  have hw := PaperLowCenters.width_add_carry q L ha
  unfold liveWidthPotential
  omega

/-- Total trajectory accounting. There is no survival or minimum-span
premise, and all iterates are those of the existing actual column model. -/
theorem live_gap_width_charge_trajectory (q : Nat → Nat) (L lo hi t : Nat)
    (ha : Admissible L q) (hlo : 1≤lo) (hhi : hi<L)
    (hr : Band q lo hi 0) :
    4*gapLength (lo,hi)+liveGapWidthPotential q L lo hi t+10*L≤
      4*gapLength (gapBounds q L lo hi t)+
        liveGapWidthPotential q L lo hi 0+10*(iterPairs q L t).1 := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
      have haCurrent := iterPairs_admissible q L t ha
      have hloCurrent := gapBounds_lower q L lo hi t
      have hhiCurrent := gapBounds_upper q L lo hi t
      have hwidthCurrent := PaperBandBudgets.iter_width q L t ha
      have hzeroCurrent := zero_gap_trajectory q L lo hi t ha (by omega) hr
      have hstep := live_gap_width_charge_step (iterPairs q L t).2
        (iterPairs q L t).1 (gapBounds q L lo hi t) haCurrent
        (by omega) (by omega) hzeroCurrent
      have hwidthNext := PaperLowCenters.width_add_carry
        (iterPairs q L t).2 (iterPairs q L t).1 haCurrent
      change (iterPairs q L (t+1)).1=(iterPairs q L t).1+
        carry (iterPairs q L t).2 (iterPairs q L t).1 at hwidthNext
      change 4*gapLength (gapBounds q L lo hi t)+
          liveGapWidthPotential q L lo hi (t+1)≤
        4*gapLength (gapBounds q L lo hi (t+1))+
          liveGapWidthPotential q L lo hi t+
            10*carry (iterPairs q L t).2 (iterPairs q L t).1 at hstep
      omega

theorem regular_initial_live_width_charge (r : Nat) (hr : 20≤r) :
    liveGapWidthPotential (regularColumns r) (phaseWord 16 r).length 8 r 0=5 := by
  change (if 8<r then
      frontPotential (regularColumns r 7)+frontPotential (regularColumns r r)
    else 0)+2*lowerPotential (regularColumns r 0)=5
  obtain ⟨h0,h7,hR⟩ := regular_front_values r hr
  rw [if_pos (by omega),h0,h7,hR]
  decide

/-- Canonical uniqueness identifies both the exact model width and its
outer pair value at any actual return. The target's parameter lower bound
follows from the monotone actual width. -/
theorem regular_model_return_data (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+4 ∧
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=1 := by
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
  have hnum : Lychrel196.orbit (val 10 D) h=
      Lychrel196.orbit (val 10 (W 10 r)) (16+h) := by
    simp only [PaperX07Predecessors.decimal_orbit_eq]
    rw [orbit_add,sixteen_step_table r 16 hr (by omega)]
  rw [hnum,he] at hc
  have ht : Agent422BaseDigits.Canonical 10 (val 10 (W 10 s))
      (digitAt (W 10 s)) (W 10 s).length := by
    simpa only [phase_zero] using phase_actual_canonical 0 s (by omega)
  have hu := canonical_columns_unique _ d (digitAt (W 10 s))
    (iterPairs (regularColumns r) D.length h).1 (W 10 s).length
    ((Agent422DecimalCompatibility.canonical_iff _ _ _).mpr hc) ht
  have hw : (iterPairs (regularColumns r) D.length h).1=2*s+4 :=
    hu.1.trans (W_length s)
  have hmono := PaperBandBudgets.iter_width (regularColumns r) D.length h
    (regular_admissible r)
  have hs : 2≤s := by omega
  have hz := (hu.2 0 hc.1).trans (columnSum_list (W 10 s) 0 ht.1)
  rw [regular_target_outer s hs] at hz
  have hcolumn : DecimalDigits.columnSum d
      (iterPairs (regularColumns r) D.length h).1 0=1 := by
    simpa only [Agent422DecimalCompatibility.columnSum_eq] using hz
  exact ⟨hw,(hfinal 0 hc.1).symm.trans hcolumn⟩

theorem regular_late_return_width_charge (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    6*r+8≤5*s := by
  obtain ⟨hw,houter⟩ := regular_model_return_data r h s hr he
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_live_width_charge r hr
  have hempty : ¬ (regularGap r h).1<(regularGap r h).2 := by
    intro hgap
    exact regular_no_return_of_gap r h s hr hgap he
  have hgapLength : gapLength (regularGap r h)=0 := by
    unfold gapLength
    omega
  have hterminal : liveGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h=8 := by
    change liveBoundaryPotential
        (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        (regularGap r h)+
      2*lowerPotential ((iterPairs (regularColumns r)
        (phaseWord 16 r).length h).2 0)=8
    rw [liveBoundaryPotential,if_neg hempty,houter]
    decide
  have hp := live_gap_width_charge_trajectory (regularColumns r)
    (phaseWord 16 r).length 8 r h (regular_admissible r) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change 4*(r-8)+liveGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h+10*(phaseWord 16 r).length≤
    4*gapLength (regularGap r h)+liveGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
        10*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hgapLength,hterminal,hinit,hw] at hp
  omega

theorem regular_return_width_charge (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    6*r+8≤5*s := by
  by_cases hsmall : m<16
  · have he' : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s) := by
      simpa only [PaperX07Predecessors.decimal_orbit_eq] using he
    exact False.elim (early_no_return m r s hm hsmall hr hs he')
  · apply regular_late_return_width_charge r (m-16) s hr
    simpa only [show 16+(m-16)=m by omega] using he

theorem integer_return_width_charge (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 6*r+8≤5*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_width_charge r m s hr hm hs he

theorem alltime_fixed_shift_width_charge (r c : Nat) (hr : 20≤r)
    (hc : 5*c<r+8) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have hg := integer_return_width_charge r m (r+c) hr hm (by omega) he
  omega

#print axioms live_gap_width_charge_step
#print axioms live_gap_width_charge_trajectory
#print axioms regular_initial_live_width_charge
#print axioms regular_model_return_data
#print axioms regular_late_return_width_charge
#print axioms regular_return_width_charge
#print axioms integer_return_width_charge
#print axioms alltime_fixed_shift_width_charge
end X07AdaptiveZeros

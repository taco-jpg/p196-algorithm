import P196.X07AdaptiveZeros.WidthCharge

/-! A terminal-sensitive refinement of the live width charge. The finite
outer potential has a larger difference between the actual phase16 outer
value 8 and the regular target outer value 1. It changes only the additive
constant: the coefficient ten per overflow remains the same. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

/-- Nonnegative potential for the exact outer-column transition, chosen
to retain transient cost on a path ending at outer pair value one. -/
def targetOuterPotential : Nat → Nat
  | 1 => 9
  | 2 => 8
  | 3 => 6
  | 4 => 4
  | 5 => 7
  | 6 => 4
  | 7 => 5
  | 8 => 3
  | 9 => 3
  | 10 => 6
  | 11 => 5
  | 12 => 3
  | 13 => 1
  | 14 => 4
  | 15 => 1
  | 16 => 2
  | _ => 0

private theorem target_finite_no_overflow :
    ∀ a ∈ List.range 19, ∀ b ∈ [0,1], 0<a → a+b<10 →
      targetOuterPotential (2*a+b)+1≤targetOuterPotential a := by decide

private theorem target_finite_overflow :
    ∀ a ∈ List.range 19, ∀ b ∈ [0,1], 0<a → 10≤a+b →
      targetOuterPotential (a+1-10*(a/10))+1≤targetOuterPotential a+4 := by decide

theorem target_outer_endpoint_values :
    targetOuterPotential 8=3 ∧ targetOuterPotential 1=9 := by decide

/-- The abstract path 8,16,7,14,5,10,1 bounds the endpoint difference
for every scalar potential satisfying these relaxed outer-edge laws.
It is an optimality certificate for this potential method, not an actual
phase16 six-step orbit claim. Integer-valued potentials are allowed. -/
theorem relaxed_outer_endpoint_gap_bound (F : Nat → Int)
    (hsmall : ∀ a b : Nat, 0<a → a≤18 → b≤1 → a+b<10 →
      F (2*a+b)+1≤F a)
    (hlarge : ∀ a b : Nat, 0<a → a≤18 → b≤1 → 10≤a+b →
      F (a+1-10*(a/10))+1≤F a+4) : F 1≤F 8+6 := by
  have h8 := hsmall 8 0 (by decide) (by decide) (by decide) (by decide)
  have h16 := hlarge 16 0 (by decide) (by decide) (by decide) (by decide)
  have h7 := hsmall 7 0 (by decide) (by decide) (by decide) (by decide)
  have h14 := hlarge 14 0 (by decide) (by decide) (by decide) (by decide)
  have h5 := hsmall 5 0 (by decide) (by decide) (by decide) (by decide)
  have h10 := hlarge 10 0 (by decide) (by decide) (by decide) (by decide)
  change F 16+1≤F 8 at h8
  change F 7+1≤F 16+4 at h16
  change F 14+1≤F 7 at h7
  change F 5+1≤F 14+4 at h14
  change F 10+1≤F 5 at h5
  change F 1+1≤F 10+4 at h10
  omega

/-- The finite certificate is lifted through the existing actual outer
column equations; the incoming bit is the computed carry of the word. -/
theorem target_outer_potential_step (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    targetOuterPotential (nextColumns q L 0)+1≤
      targetOuterPotential (q 0)+4*carry q L := by
  have hL := ha.1
  have houter := ha.2.1
  have hbound := ha.2.2.1 0 hL
  have hs := ha.2.2.2.1 0 hL
  simp only [Nat.sub_zero] at hs
  have hb := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hfinal := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hind : L=(L-1)+1 := by omega
  have hlast : carry q L=(q 0+carry q (L-1))/10 := by
    calc
      carry q L=carry q ((L-1)+1) := congrArg (carry q) hind
      _=(q (L-1)+carry q (L-1))/10 := rfl
      _=(q 0+carry q (L-1))/10 := by rw [←hs]
  have hmem : q 0 ∈ List.range 19 := by simp; omega
  have hbmem : carry q (L-1) ∈ [0,1] := by simp; omega
  by_cases hover : carry q L=0
  · have hsmall : q 0+carry q (L-1)<10 := by omega
    have hfirst : carry q 1=0 := by simp only [carry]; omega
    have he := next_column_no_overflow q L 0 hL ha.2.2.2.1 hover
    simp only [Nat.zero_add,Nat.sub_zero,carry,hover,hfirst] at he
    have hv := target_finite_no_overflow (q 0) hmem
      (carry q (L-1)) hbmem houter hsmall
    have hout : nextColumns q L 0=2*q 0+carry q (L-1) := by omega
    rw [hout,hover]
    omega
  · have hsmall : 10≤q 0+carry q (L-1) := by omega
    have hc : carry q L=1 := by omega
    have he := next_column_overflow_outer q L hL hc
    have hf : carry q 1=q 0/10 := by simp [carry]
    rw [hf] at he
    have hout : nextColumns q L 0=q 0+1-10*(q 0/10) := by omega
    have hv := target_finite_overflow (q 0) hmem
      (carry q (L-1)) hbmem houter hsmall
    rw [hout,hc]
    omega

def targetWidthPotential (q : Nat → Nat) (p : Nat×Nat) : Nat :=
  liveBoundaryPotential q p+2*targetOuterPotential (q 0)

def targetGapWidthPotential (q : Nat → Nat) (L lo hi t : Nat) : Nat :=
  targetWidthPotential (iterPairs q L t).2 (gapBounds q L lo hi t)

theorem target_gap_width_charge_step (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hlo : 1≤p.1) (hhi : p.2<L)
    (hr : Band q p.1 p.2 0) :
    4*gapLength p+targetWidthPotential (nextColumns q L) (gapStep q L p)≤
      4*gapLength (gapStep q L p)+targetWidthPotential q p+10*carry q L := by
  have hf := live_gap_potential_step q L p ha hlo hhi hr
  have ho := target_outer_potential_step q L ha
  unfold targetWidthPotential
  omega

theorem target_gap_width_charge_trajectory (q : Nat → Nat) (L lo hi t : Nat)
    (ha : Admissible L q) (hlo : 1≤lo) (hhi : hi<L)
    (hr : Band q lo hi 0) :
    4*gapLength (lo,hi)+targetGapWidthPotential q L lo hi t+10*L≤
      4*gapLength (gapBounds q L lo hi t)+
        targetGapWidthPotential q L lo hi 0+10*(iterPairs q L t).1 := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
      have haCurrent := iterPairs_admissible q L t ha
      have hloCurrent := gapBounds_lower q L lo hi t
      have hhiCurrent := gapBounds_upper q L lo hi t
      have hwidthCurrent := PaperBandBudgets.iter_width q L t ha
      have hzeroCurrent := zero_gap_trajectory q L lo hi t ha (by omega) hr
      have hstep := target_gap_width_charge_step (iterPairs q L t).2
        (iterPairs q L t).1 (gapBounds q L lo hi t) haCurrent
        (by omega) (by omega) hzeroCurrent
      have hwidthNext := PaperLowCenters.width_add_carry
        (iterPairs q L t).2 (iterPairs q L t).1 haCurrent
      change (iterPairs q L (t+1)).1=(iterPairs q L t).1+
        carry (iterPairs q L t).2 (iterPairs q L t).1 at hwidthNext
      change 4*gapLength (gapBounds q L lo hi t)+
          targetGapWidthPotential q L lo hi (t+1)≤
        4*gapLength (gapBounds q L lo hi (t+1))+
          targetGapWidthPotential q L lo hi t+
            10*carry (iterPairs q L t).2 (iterPairs q L t).1 at hstep
      omega

theorem regular_initial_target_width_charge (r : Nat) (hr : 20≤r) :
    targetGapWidthPotential (regularColumns r) (phaseWord 16 r).length 8 r 0=9 := by
  change (if 8<r then
      frontPotential (regularColumns r 7)+frontPotential (regularColumns r r)
    else 0)+2*targetOuterPotential (regularColumns r 0)=9
  obtain ⟨h0,h7,hR⟩ := regular_front_values r hr
  rw [if_pos (by omega),h0,h7,hR]
  decide

theorem regular_late_return_target_width_charge (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    6*r+10≤5*s := by
  obtain ⟨hw,houter⟩ := regular_model_return_data r h s hr he
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_target_width_charge r hr
  have hempty : ¬ (regularGap r h).1<(regularGap r h).2 := by
    intro hgap
    exact regular_no_return_of_gap r h s hr hgap he
  have hgapLength : gapLength (regularGap r h)=0 := by
    unfold gapLength
    omega
  have hterminal : targetGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h=18 := by
    change liveBoundaryPotential
        (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        (regularGap r h)+
      2*targetOuterPotential ((iterPairs (regularColumns r)
        (phaseWord 16 r).length h).2 0)=18
    rw [liveBoundaryPotential,if_neg hempty,houter]
    decide
  have hp := target_gap_width_charge_trajectory (regularColumns r)
    (phaseWord 16 r).length 8 r h (regular_admissible r) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change 4*(r-8)+targetGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h+10*(phaseWord 16 r).length≤
    4*gapLength (regularGap r h)+targetGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
        10*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hgapLength,hterminal,hinit,hw] at hp
  omega

theorem regular_return_target_width_charge (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    6*r+10≤5*s := by
  by_cases hsmall : m<16
  · have he' : orbit 10 (val 10 (W 10 r)) m=val 10 (W 10 s) := by
      simpa only [PaperX07Predecessors.decimal_orbit_eq] using he
    exact False.elim (early_no_return m r s hm hsmall hr hs he')
  · apply regular_late_return_target_width_charge r (m-16) s hr
    simpa only [show 16+(m-16)=m by omega] using he

theorem integer_return_target_width_charge (r m s : Nat) (hr : 20≤r)
    (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1)) : 6*r+10≤5*s := by
  rw [←W_value r,←W_value s] at he
  exact regular_return_target_width_charge r m s hr hm hs he

theorem alltime_fixed_shift_target_width_charge (r c : Nat) (hr : 20≤r)
    (hc : 5*c<r+10) :
    ∀ m, 1≤m → Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m≠
      11*10^(r+c)*(10^(r+c+2)-1) := by
  intro m hm he
  have hg := integer_return_target_width_charge r m (r+c) hr hm (by omega) he
  omega

#print axioms target_outer_endpoint_values
#print axioms relaxed_outer_endpoint_gap_bound
#print axioms target_outer_potential_step
#print axioms target_gap_width_charge_step
#print axioms target_gap_width_charge_trajectory
#print axioms regular_initial_target_width_charge
#print axioms regular_late_return_target_width_charge
#print axioms regular_return_target_width_charge
#print axioms integer_return_target_width_charge
#print axioms alltime_fixed_shift_target_width_charge
end X07AdaptiveZeros

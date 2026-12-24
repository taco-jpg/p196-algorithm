import P196.X07AdaptiveZeros.Local
import P196.X07AdaptiveZeros.Potential

/-! The actual coefficients immediately outside an adaptive zero interval.
The column-emission and reset laws are imported from RunAncestry. This file
keeps the complete source word and its actual normalization carries; neither
boundary port is independently assigned. A source span of at least two is
required, but its next descendant is allowed to be empty. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry

private theorem zero_interval_carry (q : Nat → Nat) (L lo hi i : Nat)
    (ha : Admissible L q) (hhi : hi≤L) (hr : Band q lo hi 0)
    (hlo : lo<i) (hii : i≤hi) : carry q i=0 := by
  have h := carry_after_constant q L 0 (i-1) ha (Or.inl rfl)
    (by omega) (hr (i-1) (by omega) (by omega))
  simpa only [show i-1+1=i by omega,reset_zero] using h

/-- Reflection identifies the actual entry carry on the high-side zero
interval with the predecessor carry of the displayed right outside cell. -/
theorem right_entry_carry (q : Nat → Nat) (L hi : Nat)
    (ha : Admissible L q) (hhi : hi<L) :
    carry q (L-hi)=(q hi+carry q (L-hi-1))/10 := by
  have hs : q (L-hi-1)=q hi := by
    have h := (ha.2.2.2.1 hi hhi).symm
    simpa only [show L-1-hi=L-hi-1 by omega] using h
  rw [carry_pred q (L-hi) (by omega),hs]

/-- Exact next left outside coefficient, including a final step that
consumes a source gap of length two. The predecessor carry is actual. -/
theorem left_front_transition (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 1≤lo) (hhi : hi<L)
    (hspan : lo+2≤hi) (hr : Band q lo hi 0) :
    nextColumns q L ((gapStep q L (lo,hi)).1-1)=
      frontStep (carry q L) (q (lo-1)) (carry q (lo-1)) := by
  have haBit := carry_bounded q L ha.2.2.1 lo (by omega)
  have hentry := carry_pred q lo (by omega)
  have hz : q lo=0 := hr lo (Nat.le_refl _) (by omega)
  have hm := band_mirror q L lo hi 0 ha (by omega) hr
  have hmirrorEnd : carry q (L-lo)=0 :=
    zero_interval_carry q L (L-hi) (L-lo) (L-lo) ha (by omega) hm
      (by omega) (Nat.le_refl _)
  have hmirrorBefore : carry q (L-1-lo)=0 :=
    zero_interval_carry q L (L-hi) (L-lo) (L-1-lo) ha (by omega) hm
      (by omega) (by omega)
  by_cases hg : carry q L=0
  · by_cases ha1 : carry q lo=1
    · have hquot : (q (lo-1)+carry q (lo-1))/10=1 := by
        rw [←hentry]
        exact ha1
      have he := next_no_overflow q L lo ha hg (by omega)
      rw [hz,ha1,hmirrorBefore] at he
      simpa [gapStep,hg,ha1,frontStep,hquot] using he
    · have ha0 : carry q lo=0 := by omega
      have hquot : (q (lo-1)+carry q (lo-1))/10=0 := by
        rw [←hentry]
        exact ha0
      have he := next_no_overflow q L (lo-1) ha hg (by omega)
      rw [show L-1-(lo-1)=L-lo by omega,hmirrorEnd] at he
      simpa [gapStep,hg,ha0,frontStep,hquot] using he
  · have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
    have hg1 : carry q L=1 := by omega
    have he := next_overflow_pos q L lo ha hg1 (by omega) (by omega)
    rw [hz,hmirrorEnd] at he
    have he' : nextColumns q L lo=q (lo-1)%10+carry q lo := by
      have hamod : carry q lo%10=carry q lo := Nat.mod_eq_of_lt (by omega)
      simp only [Nat.zero_add,Nat.add_zero,hamod] at he
      omega
    simpa only [gapStep,hg,if_false,Nat.add_sub_cancel,frontStep,←hentry] using he'

/-- Exact next right outside coefficient. The incoming carry is taken at
the reflected predecessor position, rather than chosen as a free bit. -/
theorem right_front_transition (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 1≤lo) (hhi : hi<L)
    (hspan : lo+2≤hi) (hr : Band q lo hi 0) :
    nextColumns q L (gapStep q L (lo,hi)).2=
      frontStep (carry q L) (q hi) (carry q (L-hi-1)) := by
  have hbBit := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
  have hentry := right_entry_carry q L hi ha hhi
  have hz : q (hi-1)=0 := hr (hi-1) (by omega) (by omega)
  have hcarryEnd : carry q hi=0 :=
    zero_interval_carry q L lo hi hi ha (by omega) hr
      (by omega) (Nat.le_refl _)
  have hcarryBefore : carry q (hi-1)=0 :=
    zero_interval_carry q L lo hi (hi-1) ha (by omega) hr
      (by omega) (by omega)
  by_cases hg : carry q L=0
  · by_cases hb1 : carry q (L-hi)=1
    · have hquot : (q hi+carry q (L-hi-1))/10=1 := by
        rw [←hentry]
        exact hb1
      have he := next_no_overflow q L (hi-1) ha hg (by omega)
      rw [hz,hcarryBefore,show L-1-(hi-1)=L-hi by omega,hb1] at he
      simpa [gapStep,hg,hb1,frontStep,hquot] using he
    · have hb0 : carry q (L-hi)=0 := by omega
      have hquot : (q hi+carry q (L-hi-1))/10=0 := by
        rw [←hentry]
        exact hb0
      have he := next_no_overflow q L hi ha hg hhi
      rw [hcarryEnd,show L-1-hi=L-hi-1 by omega] at he
      have he' : nextColumns q L hi=
          (q hi+carry q (L-hi-1))%10+q hi%10 := by
        simp only [Nat.add_zero] at he
        omega
      simpa [gapStep,hg,hb0,frontStep,hquot] using he'
  · have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
    have hg1 : carry q L=1 := by omega
    have he := next_overflow_pos q L hi ha hg1 (by omega) hhi
    rw [hcarryEnd,hz] at he
    have he' : nextColumns q L hi=q hi%10+carry q (L-hi) := by
      have hbmod : carry q (L-hi)%10=carry q (L-hi) := Nat.mod_eq_of_lt (by omega)
      simpa only [Nat.add_zero,Nat.zero_add,hbmod] using he
    simpa only [gapStep,hg,if_false,frontStep,←hentry] using he'

#print axioms right_entry_carry
#print axioms left_front_transition
#print axioms right_front_transition
end X07AdaptiveZeros

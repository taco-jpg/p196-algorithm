import P196.X07AdaptiveZeros.Front
import P196.X07AdaptiveZeros.FrontPairModel

/-!
Exact two-cell outside windows for one actual zero band. The nearer and
farther coefficients share the carry computed by the complete source word.
Only the deeper carry remains as an input to the pure finite transition.
The source interval has at least two cells; its descendant may be empty.
-/

namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry

/-- The left outside window is listed from the boundary outward. Its
deeper input is the actual carry before the farther old coefficient. -/
theorem left_front_pair_transition (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 2 ≤ lo) (hhi : hi < L)
    (hspan : lo+2 ≤ hi) (hr : Band q lo hi 0) :
    (nextColumns q L ((gapStep q L (lo,hi)).1-1),
      nextColumns q L ((gapStep q L (lo,hi)).1-2)) =
      frontPairStep (carry q L) (q (lo-1)) (q (lo-2)) (carry q (lo-2)) := by
  have hc : carry q (lo-1) = (q (lo-2)+carry q (lo-2))/10 := by
    rw [carry_pred q (lo-1) (by omega),show lo-1-1=lo-2 by omega]
  have hb := carry_pred q lo (by omega)
  have hbBit := carry_bounded q L ha.2.2.1 lo (by omega)
  have hz : q lo=0 := hr lo (Nat.le_refl _) (by omega)
  have hmirror : carry q (L-lo)=0 := by
    have he := right_entry_carry q L lo ha (by omega)
    have hbit := carry_bounded q L ha.2.2.1 (L-lo-1) (by omega)
    rw [hz] at he
    omega
  have hsym : q (L-lo)=q (lo-1) := by
    have h := ha.2.2.2.1 (lo-1) (by omega)
    rw [show L-1-(lo-1)=L-lo by omega] at h
    exact h.symm
  have hafter : carry q (L-lo+1)=q (lo-1)/10 := by
    simp only [carry,hmirror,hsym,Nat.add_zero]
  apply Prod.ext
  · change nextColumns q L ((gapStep q L (lo,hi)).1-1) =
      (frontPairStep (carry q L) (q (lo-1)) (q (lo-2)) (carry q (lo-2))).1
    rw [front_pair_near,←hc]
    exact left_front_transition q L lo hi ha (by omega) hhi hspan hr
  · change nextColumns q L ((gapStep q L (lo,hi)).1-2) =
      (frontPairStep (carry q L) (q (lo-1)) (q (lo-2)) (carry q (lo-2))).2
    by_cases hg : carry q L=0
    · by_cases hb1 : carry q lo=1
      · have hidx : (gapStep q L (lo,hi)).1-2=lo-1 := by
          simp [gapStep,hg,hb1] <;> omega
        rw [hidx]
        have he := next_no_overflow q L (lo-1) ha hg (by omega)
        rw [show L-1-(lo-1)=L-lo by omega,hmirror] at he
        simpa [frontPairStep,←hc,←hb,hg,hb1] using he
      · have hb0 : carry q lo=0 := by omega
        have hidx : (gapStep q L (lo,hi)).1-2=lo-2 := by
          simp [gapStep,hg,hb0]
        rw [hidx]
        have he := next_no_overflow q L (lo-2) ha hg (by omega)
        rw [show L-1-(lo-2)=L-lo+1 by omega,hafter] at he
        simpa [frontPairStep,←hc,←hb,hg,hb0] using he
    · have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
      have hg1 : carry q L=1 := by omega
      have hidx : (gapStep q L (lo,hi)).1-2=lo-1 := by
        simp [gapStep,hg] <;> omega
      rw [hidx]
      have he := next_overflow_pos q L (lo-1) ha hg1 (by omega) (by omega)
      rw [show lo-1-1=lo-2 by omega,
        show L-(lo-1)=L-lo+1 by omega,hafter] at he
      simpa [frontPairStep,←hc,hg] using he

/-- The right outside window uses the reflected actual deeper carry.
No carry between the two displayed coefficients is chosen independently. -/
theorem right_front_pair_transition (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 1 ≤ lo) (hhi : hi+1 < L)
    (hspan : lo+2 ≤ hi) (hr : Band q lo hi 0) :
    (nextColumns q L (gapStep q L (lo,hi)).2,
      nextColumns q L ((gapStep q L (lo,hi)).2+1)) =
      frontPairStep (carry q L) (q hi) (q (hi+1)) (carry q (L-hi-2)) := by
  have hc : carry q (L-hi-1) = (q (hi+1)+carry q (L-hi-2))/10 := by
    have h := right_entry_carry q L (hi+1) ha hhi
    simpa only [show L-(hi+1)=L-hi-1 by omega,
      show L-hi-1-1=L-hi-2 by omega] using h
  have hb := right_entry_carry q L hi ha (by omega)
  have hbBit := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
  have hz : q (hi-1)=0 := hr (hi-1) (by omega) (by omega)
  have hzero : carry q hi=0 := by
    have h := carry_after_constant q L 0 (hi-1) ha (Or.inl rfl) (by omega) hz
    simpa only [show hi-1+1=hi by omega,reset_zero] using h
  have hafter : carry q (hi+1)=q hi/10 := by
    simp only [carry,hzero,Nat.add_zero]
  apply Prod.ext
  · change nextColumns q L (gapStep q L (lo,hi)).2 =
      (frontPairStep (carry q L) (q hi) (q (hi+1)) (carry q (L-hi-2))).1
    rw [front_pair_near,←hc]
    exact right_front_transition q L lo hi ha hlo (by omega) hspan hr
  · change nextColumns q L ((gapStep q L (lo,hi)).2+1) =
      (frontPairStep (carry q L) (q hi) (q (hi+1)) (carry q (L-hi-2))).2
    by_cases hg : carry q L=0
    · by_cases hb1 : carry q (L-hi)=1
      · have hidx : (gapStep q L (lo,hi)).2+1=hi := by
          simp [gapStep,hg,hb1] <;> omega
        rw [hidx]
        have he := next_no_overflow q L hi ha hg (by omega)
        rw [hzero,show L-1-hi=L-hi-1 by omega] at he
        have he' : nextColumns q L hi =
            (q hi+carry q (L-hi-1))%10+q hi%10 := by omega
        simpa [frontPairStep,←hc,←hb,hg,hb1] using he'
      · have hb0 : carry q (L-hi)=0 := by omega
        have hidx : (gapStep q L (lo,hi)).2+1=hi+1 := by
          simp [gapStep,hg,hb0]
        rw [hidx]
        have he := next_no_overflow q L (hi+1) ha hg hhi
        rw [hafter,show L-1-(hi+1)=L-hi-2 by omega] at he
        have he' : nextColumns q L (hi+1) =
            (q (hi+1)+carry q (L-hi-2))%10+(q (hi+1)+q hi/10)%10 := by omega
        simpa [frontPairStep,←hc,←hb,hg,hb0] using he'
    · have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
      have hg1 : carry q L=1 := by omega
      have hidx : (gapStep q L (lo,hi)).2+1=hi+1 := by
        simp [gapStep,hg]
      rw [hidx]
      have he := next_overflow_pos q L (hi+1) ha hg1 (by omega) hhi
      rw [hafter,show hi+1-1=hi by omega,
        show L-(hi+1)=L-hi-1 by omega] at he
      have he' : nextColumns q L (hi+1) =
          (q hi+carry q (L-hi-1))%10+(q (hi+1)+q hi/10)%10 := by omega
      simpa [frontPairStep,←hc,hg] using he'

#print axioms left_front_pair_transition
#print axioms right_front_pair_transition
end X07AdaptiveZeros

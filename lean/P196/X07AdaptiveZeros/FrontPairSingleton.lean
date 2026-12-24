import P196.X07AdaptiveZeros.FrontPairActual

/-! Positive zero-entry extensions of the frozen two-cell physical adapter.
The source may be a singleton; no erasing singleton emission is used. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry

/-- A nonoverflow left boundary with zero entry has the same two-cell
map for every positive span, including a surviving singleton. -/
theorem left_front_pair_zero_entry (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 2 ≤ lo) (hhi : hi < L)
    (hpos : lo < hi) (hr : Band q lo hi 0)
    (hg : carry q L=0) (ha0 : carry q lo=0) :
    (nextColumns q L ((gapStep q L (lo,hi)).1-1),
      nextColumns q L ((gapStep q L (lo,hi)).1-2)) =
      frontPairStep (carry q L) (q (lo-1)) (q (lo-2)) (carry q (lo-2)) := by
  have hc : carry q (lo-1)=(q (lo-2)+carry q (lo-2))/10 := by
    rw [carry_pred q (lo-1) (by omega),show lo-1-1=lo-2 by omega]
  have hb := carry_pred q lo (by omega)
  have hmirror : carry q (L-lo)=0 := by
    have he := right_entry_carry q L lo ha (by omega)
    have hbit := carry_bounded q L ha.2.2.1 (L-lo-1) (by omega)
    rw [hr lo (Nat.le_refl _) hpos] at he
    omega
  have hsym : q (L-lo)=q (lo-1) := by
    have h := ha.2.2.2.1 (lo-1) (by omega)
    rw [show L-1-(lo-1)=L-lo by omega] at h
    exact h.symm
  have hafter : carry q (L-lo+1)=q (lo-1)/10 := by
    simp only [carry,hmirror,hsym,Nat.add_zero]
  have hnear := next_no_overflow q L (lo-1) ha hg (by omega)
  rw [show L-1-(lo-1)=L-lo by omega,hmirror] at hnear
  have hfar := next_no_overflow q L (lo-2) ha hg (by omega)
  rw [show L-1-(lo-2)=L-lo+1 by omega,hafter] at hfar
  have hp : (nextColumns q L (lo-1),nextColumns q L (lo-2)) =
      ((q (lo-1)+carry q (lo-1))%10+q (lo-1)%10,
        (q (lo-2)+carry q (lo-2))%10+(q (lo-2)+q (lo-1)/10)%10) := by
    apply Prod.ext
    · simpa only [Nat.add_zero] using hnear
    · exact hfar
  have hidx : (gapStep q L (lo,hi)).1=lo := by simp [gapStep,hg,ha0]
  rw [hidx]
  simpa [frontPairStep,←hc,←hb,hg,ha0] using hp

/-- The right zero-entry counterpart also retains its actual deeper
reflected carry and is valid at a positive singleton. -/
theorem right_front_pair_zero_entry (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 1 ≤ lo) (hhi : hi+1 < L)
    (hpos : lo < hi) (hr : Band q lo hi 0)
    (hg : carry q L=0) (hb0 : carry q (L-hi)=0) :
    (nextColumns q L (gapStep q L (lo,hi)).2,
      nextColumns q L ((gapStep q L (lo,hi)).2+1)) =
      frontPairStep (carry q L) (q hi) (q (hi+1)) (carry q (L-hi-2)) := by
  have hc : carry q (L-hi-1)=(q (hi+1)+carry q (L-hi-2))/10 := by
    have h := right_entry_carry q L (hi+1) ha hhi
    simpa only [show L-(hi+1)=L-hi-1 by omega,
      show L-hi-1-1=L-hi-2 by omega] using h
  have hb := right_entry_carry q L hi ha (by omega)
  have hzero : carry q hi=0 := by
    have h := carry_after_constant q L 0 (hi-1) ha (Or.inl rfl) (by omega)
      (hr (hi-1) (by omega) (by omega))
    simpa only [show hi-1+1=hi by omega,reset_zero] using h
  have hafter : carry q (hi+1)=q hi/10 := by
    simp only [carry,hzero,Nat.add_zero]
  have hnear := next_no_overflow q L hi ha hg (by omega)
  rw [hzero,show L-1-hi=L-hi-1 by omega] at hnear
  have hfar := next_no_overflow q L (hi+1) ha hg hhi
  rw [hafter,show L-1-(hi+1)=L-hi-2 by omega] at hfar
  have hp : (nextColumns q L hi,nextColumns q L (hi+1)) =
      ((q hi+carry q (L-hi-1))%10+q hi%10,
        (q (hi+1)+carry q (L-hi-2))%10+(q (hi+1)+q hi/10)%10) := by
    apply Prod.ext <;> dsimp only <;> omega
  have hidx : (gapStep q L (lo,hi)).2=hi := by simp [gapStep,hg,hb0]
  rw [hidx]
  simpa [frontPairStep,←hc,←hb,hg,hb0] using hp

#print axioms left_front_pair_zero_entry
#print axioms right_front_pair_zero_entry
end X07AdaptiveZeros

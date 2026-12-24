import P196.PaperBandBudgets.Runs

/-! Actual boundary-carry accounting for a zero interval.
The exact local arithmetic is imported from PaperBandBudgets.Runs.
No overflow clock or boundary carry is supplied independently of the word. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets

theorem no_overflow_zero_front (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hhi : hi≤L) (hr : Band q lo hi 0)
    (hg : carry q L=0) :
    Band (nextColumns q L) (lo+carry q lo) (hi-carry q (L-hi)) 0 := by
  intro i hlo hii
  have hx := carry_bounded q L ha.2.2.1 lo (by omega)
  have hy := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
  have hx0 : carry q lo/10=0 := by omega
  have hy0 : carry q (L-hi)/10=0 := by omega
  have h := reflected_run_no_overflow q L lo hi 0 ha
    (by omega) hhi hr hg i (by omega) (by omega)
  simp [runDigit,runDefect,kappa,hx0,hy0] at h
  have hleft : (if i=lo then (carry q lo:Int) else 0)=0 := by
    split <;> omega
  have hright : (if i+1=hi then (carry q (L-hi):Int) else 0)=0 := by
    split <;> omega
  rw [hleft,hright] at h
  omega

theorem overflow_zero_front (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hhi : hi≤L) (hr : Band q lo hi 0)
    (hg : carry q L=1) :
    Band (nextColumns q L) (lo+1) hi 0 := by
  intro i hlo hii
  have hx := carry_bounded q L ha.2.2.1 lo (by omega)
  have hy := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
  have hx0 : carry q lo/10=0 := by omega
  have hy0 : carry q (L-hi)/10=0 := by omega
  have h := reflected_run_overflow q L lo hi 0 ha
    (by omega) hhi hr hg i (by omega) hii
  simpa [runDigit,kappa,hx0,hy0] using h

def gapStep (q : Nat → Nat) (L : Nat) (p : Nat×Nat) : Nat×Nat :=
  if carry q L=0 then
    (p.1+carry q p.1,p.2-carry q (L-p.2))
  else (p.1+1,p.2)

theorem gapStep_lower (q : Nat → Nat) (L : Nat) (p : Nat×Nat) :
    p.1≤(gapStep q L p).1 := by
  unfold gapStep
  split <;> simp only <;> omega

theorem gapStep_upper (q : Nat → Nat) (L : Nat) (p : Nat×Nat) :
    (gapStep q L p).2≤p.2 := by
  unfold gapStep
  split <;> simp only <;> omega

/-- Exhausted intervals remain valid. A positive span is used only when
this invariant supplies an obstruction to a later ordinary return. -/
theorem zero_gap_step (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hhi : p.2≤L) (hr : Band q p.1 p.2 0) :
    Band (nextColumns q L) (gapStep q L p).1 (gapStep q L p).2 0 := by
  by_cases hg : carry q L=0
  · simpa only [gapStep,hg,if_true] using
      no_overflow_zero_front q L p.1 p.2 ha hhi hr hg
  · have hc := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
    have hg1 : carry q L=1 := by omega
    simpa only [gapStep,hg,if_false] using
      overflow_zero_front q L p.1 p.2 ha hhi hr hg1

#print axioms no_overflow_zero_front
#print axioms overflow_zero_front
#print axioms gapStep_lower
#print axioms gapStep_upper
#print axioms zero_gap_step
end X07AdaptiveZeros


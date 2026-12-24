import P196.PaperBandBudgets.Spacers

/-!
Sufficiency of the two allowed neutral-run forms for an overflowing step
whose next pair coefficients are small. The interval includes both physical
boundary coefficients; the actual carry and both reflected ports are retained.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- A high/high neutral run, or a single nine between two zero coefficients,
produces only coefficients at most nine on its complete affected interval.
This is local sufficiency: coefficients outside `[a,b]` are not constrained. -/
theorem nine_run_sufficient (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hr : MaximalRun q L 9 a b)
    (hal : 0 < a) (hbr : b < L) (hg : carry q L = 1)
    (hshape :
      (10 ≤ q (a - 1) ∧ 10 ≤ q b) ∨
      (b = a + 1 ∧ q (a - 1) = 0 ∧ q b = 0)) :
    ∀ i, a ≤ i → i ≤ b → nextColumns q L i ≤ 9 := by
  obtain ⟨hleft, hright⟩ :=
    nine_overflow_boundaries q L a b ha hr hal hbr hg
  have hpbound : q (a - 1) ≤ 18 := ha.2.2.1 _ (by have := hr.1; omega)
  have htbound : q b ≤ 18 := ha.2.2.1 _ hbr
  intro i hai hib
  rcases hshape with ⟨hp, ht⟩ | ⟨hsize, hp, ht⟩
  · have hkp : kap (q (a - 1)) = 1 := if_pos hp
    have hkt : kap (q b) = 1 := if_pos ht
    rw [hkp, hkt] at hleft hright
    by_cases hia : i = a
    · subst i
      omega
    · by_cases hib' : i = b
      · subst i
        omega
      · have hband := nine_run_overflow q L a b ha hr.1 hr.2.1 hr.2.2.1 hg
        obtain ⟨hca, hcb⟩ := nine_flank_carries q L a b ha hr hal hbr
        rw [hca, hcb, hkp, hkt] at hband
        have hz : nextColumns q L i = 0 := by
          simpa using hband i (by omega) (by omega)
        omega
  · have hk0 : kap 0 = 0 := by decide
    rw [hp, ht, hk0] at hleft hright
    have hi : i = a ∨ i = b := by omega
    rcases hi with rfl | rfl <;> omega

#print axioms nine_run_sufficient

end Direct196Nongrowth

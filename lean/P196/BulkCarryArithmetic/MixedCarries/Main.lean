import P196.BulkCarryArithmetic.MixedCarries.Divisibility

/-! REPORT_204 Theorem 5: a nonconstant returning bulk needs a mixed phase. -/

namespace PaperMixedCarries

open PaperBulkFixedPoints

/-- This is a finite-cycle obstruction for actual bulk maps. It allows
an arbitrary clock itinerary and a rotation or reflection at the return. -/
theorem uniform_return_constant (m : Nat) (g : Nat → Bool) (q c h : Nat → Row)
    (hs : UniformTrajectory m g q c h) (j : Nat) (hj : j < m)
    (hzero : g j = false) (hr : Returned (q 0) (q m)) :
    ∀ i, q 0 i = q 0 0 := by
  have lift (d : Int) (hd : Common d (q 0)) : Common (2*d) (q 0) :=
    return_common hr (2*d) (sequence_amplifies m g q c h hs j hj hzero d hd)
  have h1 : Common 1 (q 0) := by intro i; exact ⟨difference (q 0) i,by simp⟩
  have h2 := lift 1 h1
  have h4 := lift 2 h2
  have h8 := lift 4 h4
  have h16 := lift 8 h8
  have h32 := lift 16 h16
  have hs0 := (hs 0 (by omega)).1.coefficients
  exact common_thirty_two_constant (q 0) hs0 h32

/-- Every nonconstant cyclic bulk return with a no-overflow phase contains
both a coefficient below nine and a coefficient above nine in some phase.
Periodic carry-stream consistency is part of each actual cyclic step. -/
theorem returning_bulk_requires_mixed (p m : Nat) (g : Nat → Bool)
    (q c h : Nat → Row)
    (hs : ∀ t, t < m → CyclicStep p (g t) (q t) (q (t + 1)) (c t) (h t))
    (j : Nat) (hj : j < m) (hzero : g j = false)
    (hr : Returned (q 0) (q m)) (hn : ∃ i, q 0 i ≠ q 0 0) :
    ∃ t, t < m ∧ Mixed (q t) := by
  classical
  by_cases hex : ∃ t, t < m ∧ Mixed (q t)
  · exact hex
  · have hu : UniformTrajectory m g q c h := by
      intro t ht
      have s := hs t ht
      refine ⟨s.toStep,s.uniform_of_not_mixed ?_⟩
      intro hm
      exact hex ⟨t,ht,hm⟩
    have hc := uniform_return_constant m g q c h hu j hj hzero hr
    obtain ⟨i,hi⟩ := hn
    exact False.elim (hi (hc i))

#print axioms CyclicStep.uniform_of_not_mixed
#print axioms Step.uniform_output
#print axioms Step.difference_formula
#print axioms sequence_amplifies
#print axioms return_common
#print axioms uniform_return_constant
#print axioms returning_bulk_requires_mixed

end PaperMixedCarries

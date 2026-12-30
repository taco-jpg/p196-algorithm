import P196.BulkCarryArithmetic.MixedCarries.Quantitative
import P196.CentreGeometry.LowCentres.Quantitative

/-! The quantitative bulk theorem with the actual ordinary decimal clock.
The supplied bulk must remain governed by the exact interior Step equations;
in particular this does not cover a region replaced by moving interfaces. -/

namespace PaperMixedCarries

open PaperBulkFixedPoints DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory

def actualClock (source : Nat → Nat) (L t : Nat) : Bool :=
  decide (carry (iterPairs source L t).2 (iterPairs source L t).1 = 1)

theorem actual_clock_four_block (source : Nat → Nat) (L : Nat)
    (ha : Admissible L source) (a : Nat) :
    ∃ j, j < 4 ∧ actualClock source L (a+j) = false := by
  obtain ⟨j,hj,hz⟩ := PaperLowCenters.four_step_nonoverflow
    (iterPairs source L a).2 (iterPairs source L a).1
    (iterPairs_admissible source L a ha)
  rw [PaperLowCenters.iterPairs_add] at hz
  exact ⟨j,hj,by simp [actualClock,hz]⟩

/-- The clock is obtained from the actual iterated full column word;
no periodic or future clock premise is assumed. -/
theorem actual_clock_twenty_step_collapse (source : Nat → Nat) (L : Nat)
    (ha : Admissible L source) (q c h : Nat → Row)
    (hs : UniformTrajectory 20 (actualClock source L) q c h) :
    ∀ i, q 20 i = q 20 0 :=
  twenty_step_uniform_collapse (actualClock source L) q c h hs
    (fun b _ => actual_clock_four_block source L ha (4*b))

/-- Every positive ordinary integer supplies the admissible physical clock
through its canonical digits. The tracked bulk's exact local normalization
and persistence hypotheses are retained. -/
theorem ordinary_twenty_step_collapse (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (q c h : Nat → Row)
    (hs : UniformTrajectory 20 (actualClock (columnSum d L) L) q c h) :
    ∀ i, q 20 i = q 20 0 :=
  actual_clock_twenty_step_collapse (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) q c h hs

/-- With an actual ordinary clock, any return of duration at least four
has the no-overflow phase required by the mixed-carry theorem. -/
theorem ordinary_return_requires_mixed (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (p m : Nat) (hm : 4 ≤ m) (q c h : Nat → Row)
    (hs : ∀ t, t < m → CyclicStep p (actualClock (columnSum d L) L t)
      (q t) (q (t+1)) (c t) (h t))
    (hr : Returned (q 0) (q m)) (hn : ∃ i, q 0 i ≠ q 0 0) :
    ∃ t, t < m ∧ Mixed (q t) := by
  obtain ⟨j,hj,hz⟩ := actual_clock_four_block (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) 0
  exact returning_bulk_requires_mixed p m (actualClock (columnSum d L) L)
    q c h hs j (by omega) (by simpa using hz) hr hn

#print axioms four_block_power
#print axioms twenty_step_uniform_collapse
#print axioms actual_clock_four_block
#print axioms actual_clock_twenty_step_collapse
#print axioms ordinary_twenty_step_collapse
#print axioms ordinary_return_requires_mixed

end PaperMixedCarries

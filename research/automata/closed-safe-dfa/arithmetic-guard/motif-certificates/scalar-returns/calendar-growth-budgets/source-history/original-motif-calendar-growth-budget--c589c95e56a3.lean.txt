import P196.OriginalMotifCycleSign
import P196.OriginalMotifReturnSeam

/-!
The numeric growth bit in a scalar cap calendar is the NEXT original
edge's overflow. A complete Frame return therefore rotates the overflow
schedule, including the last-to-first seam, without changing its sum.

The existing CycleSign overflow/copy budget is used unchanged. Only a
finite-sum adapter is added, using the qualified DecimalMass wordSum
shift theorem. Original caps, true centers, ports and edge layouts remain
in the supplied complete MotifEdges. Individual projected-core copy gains
are not identified with the original gains.

SOURCE_ONLY_UNCOMPILED. No compiler or native execution.
-/
namespace P196.OriginalMotifCalendarGrowthBudget

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifCycleSign
open P196.OriginalMotifReturnSeam

set_option autoImplicit false
set_option Elab.async false

private theorem budgetSum_wordSum (h : Nat → Nat) (n : Nat) :
    budgetSum h n = DecimalMass.wordSum h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [budgetSum, DecimalMass.wordSum, ih]

private theorem budgetSum_congr_bounded (a b : Nat → Nat) (p : Nat)
    (he : ∀ j, j < p → a j = b j) :
    budgetSum a p = budgetSum b p := by
  exact (budgetSum_wordSum a p).trans
    ((DecimalMass.wordSum_congr a b p he).trans
      (budgetSum_wordSum b p).symm)

/-- The next-phase rotation preserves the finite sum, including p = 1. -/
theorem budgetSum_cyclic_next (h : Nat → Nat) (p : Nat) (hp : 0 < p) :
    budgetSum (fun j => h ((j+1) % p)) p = budgetSum h p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n+1 := ⟨p-1, by omega⟩
  have hshort :
      budgetSum (fun j => h ((j+1) % (n+1))) n =
        budgetSum (fun j => h (j+1)) n := by
    apply budgetSum_congr_bounded
    intro j hj
    rw [Nat.mod_eq_of_lt (by omega : j+1 < n+1)]
  have hshift := DecimalMass.wordSum_shift h n
  rw [← budgetSum_wordSum h (n+1),
    ← budgetSum_wordSum (fun j => h (j+1)) n] at hshift
  change budgetSum (fun j => h ((j+1) % (n+1))) n +
    h ((n+1) % (n+1)) = budgetSum h (n+1)
  rw [Nat.mod_self, hshort]
  omega

/-- The exact next-edge schedule of a returned calendar has the original
copy-gain budget. No growth-budget theorem is reproved here. -/
theorem returned_calendar_growth_budget
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (grow gain : Nat → Nat)
    (hgrow : ∀ j (hj : j < p),
      grow j = (e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow)
    (hgain : ∀ j (hj : j < p), gain j = (e j hj).added) :
    budgetSum grow p = 2 * ((f 0).motif.length * budgetSum gain p) := by
  let h : Nat → Nat := fun j =>
    if hj : j < p then (e j hj).overflow else 0
  have hh : ∀ j (hj : j < p), h j = (e j hj).overflow := by
    intro j hj
    simp only [h, dif_pos hj]
  have hnext : ∀ j, j < p → grow j = h ((j+1) % p) := by
    intro j hj
    rw [hh ((j+1) % p) (Nat.mod_lt (j+1) hp)]
    exact hgrow j hj
  have hs := budgetSum_congr_bounded grow
    (fun j => h ((j+1) % p)) p hnext
  rw [budgetSum_cyclic_next h p hp] at hs
  exact hs.trans (returned_cycle_overflow_budget
    p f e hreturn h gain hh hgain)

/-- For singleton full Frame returns, any supplied actual next edges give
total numeric growth exactly twice the original total copy gain. The
qualified source-carry identity fixes the final seam as well as interiors. -/
theorem returned_next_edges_singleton_growth
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0) (hsingleton : (f 0).motif.length = 1)
    (next : ∀ j, j < p → Σ b : Frame, MotifEdge (f (j+1)) b)
    (grow gain : Nat → Nat)
    (hgrow : ∀ j (hj : j < p), grow j = (next j hj).2.overflow)
    (hgain : ∀ j (hj : j < p), gain j = (e j hj).added) :
    budgetSum grow p = 2 * budgetSum gain p := by
  have hnext : ∀ j (hj : j < p),
      grow j = (e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow := by
    intro j hj
    exact (hgrow j hj).trans
      (returned_next_edge_overflow p hp f e hreturn j hj (next j hj).2)
  have hb := returned_calendar_growth_budget
    p hp f e hreturn grow gain hnext hgain
  simpa only [hsingleton, Nat.one_mul] using hb

#print axioms P196.OriginalMotifCalendarGrowthBudget.budgetSum_cyclic_next
#print axioms P196.OriginalMotifCalendarGrowthBudget.returned_calendar_growth_budget
#print axioms P196.OriginalMotifCalendarGrowthBudget.returned_next_edges_singleton_growth

end P196.OriginalMotifCalendarGrowthBudget

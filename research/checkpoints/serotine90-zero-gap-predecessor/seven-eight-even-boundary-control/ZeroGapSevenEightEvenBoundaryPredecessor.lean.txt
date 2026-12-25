import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl

/-!
One complete nongrowing predecessor of the fixed width30 F8 control.
This certificate verifies one bounded edge only. The imported Control module
retains the downstream history. No original196 occurrence is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryPredecessor

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def predecessorRow (i : Nat) : Nat :=
  (#[4, 9, 15, 4, 4, 9, 9, 9, 12, 3, 13, 12, 9, 6, 1, 1, 6, 9, 12, 13, 3, 12, 9, 9, 9, 4, 4, 15, 9, 4] : Array Nat).getD i 0

def predecessorCarry (i : Nat) : Nat :=
  (#[0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0] : Array Nat).getD i 0

private theorem predecessor_finite :
    ∀ i : Fin 30,
      predecessorRow i ≤ 18 ∧
      predecessorRow i = predecessorRow (30-1-i.val) ∧
      (i.val = 30-1-i.val → predecessorRow i % 2 = 0) := by
  decide

private theorem predecessor_admissible : Admissible 30 predecessorRow := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    exact (predecessor_finite ⟨i, hi⟩).1
  · intro i hi
    exact (predecessor_finite ⟨i, hi⟩).2.1
  · intro i hi hcentre
    exact (predecessor_finite ⟨i, hi⟩).2.2 hcentre

/- All31 actual carry cuts and all30 successor coefficients are checked.
The closed value and next-width facts belong to the same literal predecessor. -/
set_option synthInstance.maxSize 4096 in
private theorem checked_predecessor :
    carry predecessorRow 30 = 0 ∧
    (∀ i : Fin 31, carry predecessorRow i = predecessorCarry i) ∧
    (∀ i : Fin 30,
      nextColumns predecessorRow 30 i.val =
        _root_.P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.controlRow 0 i.val) ∧
    nextWidth predecessorRow 30 = 30 ∧
    DecimalDigits.value predecessorRow 30 = 505450002442961170334299945594 := by
  decide

/-- The complete width30 control has an admissible actual nongrowth predecessor. -/
theorem even_boundary_control_has_nongrowth_predecessor :
    ∃ p : Nat → Nat,
      Admissible 30 p ∧
      carry p 30 = 0 ∧
      ∀ i, i < 30 →
        nextColumns p 30 i =
          _root_.P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.controlRow 0 i := by
  obtain ⟨hcarry, _, hnext, _, _⟩ := checked_predecessor
  refine ⟨predecessorRow, predecessor_admissible, hcarry, ?_⟩
  intro i hi
  exact hnext ⟨i, hi⟩

#print axioms even_boundary_control_has_nongrowth_predecessor

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryPredecessor

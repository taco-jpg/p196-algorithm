import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator

/-! Local negative-transition separators for the accepted native Reach relation.
UNCOMPILED source. A supplied seed-containing finite closed set excludes the pivot.
Only transition columns used to preserve that particular closed set are required.
No arbitrary forward-closed Rc witness is assumed exact; CutSupport stays explicit.
Numeric ID interpretation and finite certificate execution remain separate. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Localized
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Column (N : Nat) := Fin N × Nat

/-- The literal native rows, canonical source/target indices and both DFA
transitions are retained. This is a finite-set closure premise, not leastness. -/
def ClosedOn {N : Nat} (reference : DFA N) (cells : List (ReachDepth.Cell N)) : Prop :=
  (profileRep 0, (reference.start, reference.start)) ∈ cells ∧
    ∀ i, i < 45 → ∀ letter, letter < 19 →
    ∀ target out, (target, out) ∈ stepRows i letter →
    ∀ a b : Fin N, (profileRep i, (a, b)) ∈ cells →
      (profileRep target, (reference.step a letter, reference.step b out)) ∈ cells

/-- Both original columns of every applicable native edge are covered.
A numeric consumer must additionally check the listed letters are below19. -/
def Covers {N : Nat} (cells : List (ReachDepth.Cell N))
    (columns : List (Column N)) : Prop :=
  ∀ i, i < 45 → ∀ letter, letter < 19 →
  ∀ target out, (target, out) ∈ stepRows i letter →
  ∀ a b : Fin N, (profileRep i, (a, b)) ∈ cells →
    (a, letter) ∈ columns ∧ (b, out) ∈ columns

def Clause {N : Nat} (reference : DFA N) (pivot : ReachDepth.Cell N)
    (columns : List (Column N)) (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) : Prop :=
  ¬ rc pivot.1 pivot.2.1 pivot.2.2 ∨
    ∃ column, column ∈ columns ∧
      M.step column.1 column.2 ≠ reference.step column.1 column.2

/-- Matching only the selected columns preserves this particular closed set. -/
theorem agreement_preserves_closed_set {N : Nat}
    (reference M : DFA N) (cells : List (ReachDepth.Cell N))
    (columns : List (Column N))
    (hclosed : ClosedOn reference cells) (hcover : Covers cells columns)
    (hagrees : ∀ column, column ∈ columns →
      M.step column.1 column.2 = reference.step column.1 column.2) :
    ClosedOn M cells := by
  refine ⟨?_, ?_⟩
  · exact hclosed.1
  · intro i hi letter hl target out hrow a b hcell
    obtain ⟨hin, hout⟩ := hcover i hi letter hl target out hrow a b hcell
    have heqin := hagrees (a, letter) hin
    have heqout := hagrees (b, out) hout
    change M.step a letter = reference.step a letter at heqin
    change M.step b out = reference.step b out at heqout
    rw [heqin, heqout]
    exact hclosed.2 i hi letter hl target out hrow a b hcell

private theorem closed_contains_reach {N : Nat} (M : DFA N)
    (cells : List (ReachDepth.Cell N)) (hclosed : ClosedOn M cells)
    {target : Nat} {a b : Fin N} (hr : Reach M target a b) :
    (target, (a, b)) ∈ cells := by
  induction hr with
  | initial => exact hclosed.1
  | @step i letter target out a b hi hl hrow previous ih =>
      exact hclosed.2 i hi letter hl target out hrow a b ih

/-- A supported Rc pivot outside the closed certificate requires a mismatch
in a covered column. Unused columns and other Rc cells provide no escape. -/
theorem valid_for_supported_witness {N : Nat}
    (reference : DFA N) (cells : List (ReachDepth.Cell N))
    (columns : List (Column N)) (pivot : ReachDepth.Cell N)
    (hclosed : ClosedOn reference cells) (hcover : Covers cells columns)
    (hexcluded : pivot ∉ cells) (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) (hcuts : CutSupport M rc) :
    Clause reference pivot columns M rc := by
  classical
  by_cases hmismatch : ∃ column, column ∈ columns ∧
      M.step column.1 column.2 ≠ reference.step column.1 column.2
  · exact Or.inr hmismatch
  · apply Or.inl
    intro hrc
    have hagrees : ∀ column, column ∈ columns →
        M.step column.1 column.2 = reference.step column.1 column.2 := by
      intro column hcolumn
      apply Classical.byContradiction
      intro hne
      exact hmismatch ⟨column, hcolumn, hne⟩
    have hclosedM := agreement_preserves_closed_set
      reference M cells columns hclosed hcover hagrees
    exact hexcluded (closed_contains_reach M cells hclosedM
      (cut_support_subset M rc hcuts pivot.1 pivot.2.1 pivot.2.2 hrc))

/-- If every selected key is a genuine native letter, the local separator
implies the accepted full-column separator. No size reduction is assumed. -/
theorem local_implies_compact {N : Nat}
    (reference : DFA N) (pivot : ReachDepth.Cell N)
    (columns : List (Column N))
    (hletters : ∀ column, column ∈ columns → column.2 < 19)
    (M : DFA N) (rc : Nat → Fin N → Fin N → Prop)
    (hlocal : Clause reference pivot columns M rc) :
    Compact.Clause reference pivot M rc := by
  rcases hlocal with hnegative | ⟨column, hcolumn, hdifferent⟩
  · exact Or.inl hnegative
  · exact Or.inr ⟨column.1, ⟨column.2, hletters column hcolumn⟩, hdifferent⟩

/-- The original reference assignment falsifies the local clause whenever
its selected pivot is true, independently of all unselected columns. -/
theorem falsified_by_reference {N : Nat}
    (reference : DFA N) (pivot : ReachDepth.Cell N)
    (columns : List (Column N))
    (rc : Nat → Fin N → Fin N → Prop)
    (htrue : rc pivot.1 pivot.2.1 pivot.2.2) :
    ¬ Clause reference pivot columns reference rc := by
  intro hclause
  rcases hclause with hnegative | ⟨column, _hcolumn, hdifferent⟩
  · exact hnegative htrue
  · exact hdifferent rfl

#print axioms agreement_preserves_closed_set
#print axioms valid_for_supported_witness
#print axioms local_implies_compact
#print axioms falsified_by_reference
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Localized

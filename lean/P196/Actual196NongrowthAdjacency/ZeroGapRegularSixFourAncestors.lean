import P196.Foundations.LychrelDigitSums

/-! Four complete nongrowth edges into the fixed regular-six target.
Only the four new earlier edges are evaluated. The existing later growth
collision is not reproved. No occurrence on the orbit of196 is asserted. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapRegularSixFourAncestors

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Literal finite target from the accepted positive growth collision. -/
def regularSixTarget (i : Nat) : Nat :=
  (#[18, 0, 9, 9, 9, 9, 9, 9, 14, 3, 4, 1, 8, 5, 6, 5, 8, 1, 4, 3, 14, 9, 9, 9, 9, 9, 9, 0, 18] : Array Nat).getD i 0

def ancestorRow (r i : Nat) : Nat :=
  match r with
  | 0 => (#[1, 2, 10, 9, 4, 7, 7, 4, 1, 18, 16, 15, 8, 8, 12, 8, 8, 15, 16, 18, 1, 4, 7, 7, 4, 9, 10, 2, 1] : Array Nat).getD i 0
  | 1 => (#[2, 5, 0, 9, 9, 14, 14, 8, 3, 17, 14, 11, 17, 17, 4, 17, 17, 11, 14, 17, 3, 8, 14, 14, 9, 9, 0, 5, 2] : Array Nat).getD i 0
  | 2 => (#[4, 10, 1, 9, 9, 9, 9, 17, 7, 15, 10, 4, 16, 15, 10, 15, 16, 4, 10, 15, 7, 17, 9, 9, 9, 9, 1, 10, 4] : Array Nat).getD i 0
  | 3 => (#[9, 0, 4, 9, 9, 9, 9, 14, 16, 11, 1, 10, 13, 12, 2, 12, 13, 10, 1, 11, 16, 14, 9, 9, 9, 9, 4, 0, 9] : Array Nat).getD i 0
  | _ => regularSixTarget i

private theorem ancestor_zero_finite :
    ∀ i : Fin 29,
      ancestorRow 0 i ≤ 18 ∧
      ancestorRow 0 i = ancestorRow 0 (29-1-i.val) ∧
      (i.val = 29-1-i.val → ancestorRow 0 i % 2 = 0) := by
  decide

#check ancestor_zero_finite

private theorem ancestor_zero_admissible :
    Admissible 29 (ancestorRow 0) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    exact (ancestor_zero_finite ⟨i, hi⟩).1
  · intro i hi
    exact (ancestor_zero_finite ⟨i, hi⟩).2.1
  · intro i hi hcentre
    exact (ancestor_zero_finite ⟨i, hi⟩).2.2 hcentre

#check ancestor_zero_admissible

set_option synthInstance.maxSize 16384 in
private theorem checked_ancestry_edge_zero :
    carry (ancestorRow 0) 29 = 0 ∧
    nextWidth (ancestorRow 0) 29 = 29 ∧
    (∀ i : Fin 29,
      nextColumns (ancestorRow 0) 29 i.val =
        ancestorRow (0+1) i.val) := by
  decide

#check checked_ancestry_edge_zero

set_option synthInstance.maxSize 16384 in
private theorem checked_ancestry_edge_one :
    carry (ancestorRow 1) 29 = 0 ∧
    nextWidth (ancestorRow 1) 29 = 29 ∧
    (∀ i : Fin 29,
      nextColumns (ancestorRow 1) 29 i.val =
        ancestorRow (1+1) i.val) := by
  decide

#check checked_ancestry_edge_one

set_option synthInstance.maxSize 16384 in
private theorem checked_ancestry_edge_two :
    carry (ancestorRow 2) 29 = 0 ∧
    nextWidth (ancestorRow 2) 29 = 29 ∧
    (∀ i : Fin 29,
      nextColumns (ancestorRow 2) 29 i.val =
        ancestorRow (2+1) i.val) := by
  decide

#check checked_ancestry_edge_two

set_option synthInstance.maxSize 16384 in
private theorem checked_ancestry_edge_three :
    carry (ancestorRow 3) 29 = 0 ∧
    nextWidth (ancestorRow 3) 29 = 29 ∧
    (∀ i : Fin 29,
      nextColumns (ancestorRow 3) 29 i.val =
        ancestorRow (3+1) i.val) := by
  decide

#check checked_ancestry_edge_three

set_option synthInstance.maxSize 16384 in
private theorem checked_ancestry_edges :
    ∀ r : Fin 4,
      carry (ancestorRow r.val) 29 = 0 ∧
      nextWidth (ancestorRow r.val) 29 = 29 ∧
      (∀ i : Fin 29,
        nextColumns (ancestorRow r.val) 29 i.val =
          ancestorRow (r.val+1) i.val) := by
  intro r
  have hr : r.val < 4 := r.isLt
  have hcases : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · simpa only [h0] using checked_ancestry_edge_zero
  · simpa only [h1] using checked_ancestry_edge_one
  · simpa only [h2] using checked_ancestry_edge_two
  · simpa only [h3] using checked_ancestry_edge_three

#check checked_ancestry_edges

/-- The fixed regular-six target retains four admissible-history predecessors.
This is a finite physical-history counterexample to universal exclusion by
four nongrowth ancestors alone, not an actual196 history or palindrome. -/
theorem regular_six_has_four_nongrowth_ancestors :
    Admissible 29 (ancestorRow 0) ∧
    (∀ r, r < 4 →
      carry (ancestorRow r) 29 = 0 ∧
      nextWidth (ancestorRow r) 29 = 29 ∧
      ∀ i, i < 29 →
        nextColumns (ancestorRow r) 29 i = ancestorRow (r+1) i) ∧
    ancestorRow 4 = regularSixTarget := by
  refine ⟨ancestor_zero_admissible, ?_, rfl⟩
  intro r hr
  obtain ⟨hc, hw, he⟩ := checked_ancestry_edges ⟨r, hr⟩
  exact ⟨hc, hw, fun i hi => he ⟨i, hi⟩⟩

#print axioms regular_six_has_four_nongrowth_ancestors

end P196.Actual196NongrowthAdjacency.ZeroGapRegularSixFourAncestors

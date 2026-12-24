import P196.Direct196Overflow.AZeroTenLayerModel

/-!
A width-conditional dead-state rule for the ORIGINAL ten transducers.
It does not remove arbitrary physical centres. An actual continuation
of the stated length is required. No cached row is assumed complete.
-/
namespace Direct196Overflow.AZeroColumnLookahead
open Direct196Overflow.AZeroTenLayerStrip
set_option autoImplicit false
set_option Elab.async false

def HomogeneousColumn (ss ts : List FState) : Prop :=
  ∃ a xs, a ≤ 18 ∧
    RawColumn (List.replicate 11 none) ss ts (a :: xs)

def successors (ss : List FState) : List (List FState × List Nat) :=
  (List.range 19).flatMap fun a =>
    advance ss (List.replicate 11 none) a

theorem homogeneous_column_mem (ss ts : List FState)
    (h : HomogeneousColumn ss ts) :
    ∃ xs, (ts,xs) ∈ successors ss := by
  obtain ⟨a,xs,ha,hcolumn⟩ := h
  refine ⟨a :: xs,?_⟩
  unfold successors
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  exact raw_column_advance_complete hcolumn

/-- True means there is no original continuation of this many columns.
Zero columns are always available. A leaf is blocked at length1. -/
def blocked : Nat → List FState → Bool
  | 0,_ => false
  | n+1,ss => (successors ss).all fun edge => blocked n edge.1

theorem blocked_excludes_original_path (n : Nat)
    (path : Nat → List FState) (hb : blocked n (path 0) = true)
    (hstep : ∀ i, i < n →
      HomogeneousColumn (path i) (path (i+1))) : False := by
  induction n generalizing path with
  | zero =>
      simpa [blocked] using hb
  | succ n ih =>
      obtain ⟨xs,hm⟩ := homogeneous_column_mem (path 0) (path 1)
        (hstep 0 (by omega))
      change (successors (path 0)).all
        (fun edge => blocked n edge.1) = true at hb
      have ht : blocked n (path 1) = true :=
        (List.all_eq_true.mp hb) (path 1,xs) hm
      apply ih (fun i => path (i+1)) ht
      intro i hi
      exact hstep (i+1) (by omega)

/-- The guard is explicit. For the late R application, bound=23 comes
from a separately proved SAME-row width47 statement. No such physical
width or ordinary-clock fact is supplied by this generic lemma. -/
theorem discard_only_with_remaining_columns (bound k needed : Nat)
    (hfit : k+needed ≤ bound) (path : Nat → List FState)
    (hstep : ∀ i, k ≤ i → i < bound →
      HomogeneousColumn (path i) (path (i+1))) :
    blocked needed (path k) ≠ true := by
  intro hb
  apply blocked_excludes_original_path needed (fun j => path (k+j)) hb
  intro i hi
  have hs := hstep (k+i) (by omega) (by omega)
  simpa only [Nat.add_assoc] using hs

#print axioms homogeneous_column_mem
#print axioms blocked_excludes_original_path
#print axioms discard_only_with_remaining_columns
end Direct196Overflow.AZeroColumnLookahead

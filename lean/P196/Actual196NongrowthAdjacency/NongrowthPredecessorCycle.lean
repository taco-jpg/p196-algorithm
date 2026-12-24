import P196.Drafts.Agent3TwoHistory.ActualWords

/-! Source-only obstruction to an earlier-palindrome shortcut.  These are
the original even mirrored coefficient-word fibers, with three shared
nongrowth transitions.  No integer orbit membership is asserted. -/
namespace P196.Actual196NongrowthAdjacency.NongrowthPredecessorCycle
open P196.Agent9.InverseFibers

def qTail : Nat → List Symbol
  | 0 => [17, 10, 8, 7]
  | j+1 => 8 :: 10 :: 8 :: 10 :: qTail j
def rTail : Nat → List Symbol
  | 0 => [8, 15, 3, 13]
  | j+1 => 4 :: 5 :: 4 :: 5 :: rTail j
def tTail : Nat → List Symbol
  | 0 => [14, 7, 1, 16]
  | j+1 => 12 :: 2 :: 2 :: 2 :: tTail j
def uTail : Nat → List Symbol
  | 0 => [7, 3, 10, 17]
  | j+1 => 6 :: 1 :: 1 :: 1 :: uTail j
def qHalf (j : Nat) : List Symbol := 10 :: qTail j
def rHalf (j : Nat) : List Symbol := 5 :: rTail j
def tHalf (j : Nat) : List Symbol := 2 :: tTail j
def uHalf (j : Nat) : List Symbol := 1 :: uTail j

private theorem first_tail_path (j : Nat) :
    Path (qTail j) 0 ((rTail j).map Fin.val) := by
  induction j with
  | zero =>
    change Path [17, 10, 8, 7] 0 [8, 15, 3, 13]
    exact ⟨1, by decide, 2, by decide, 1, by decide, 3, by decide, rfl⟩
  | succ j ih =>
    change Path (8 :: 10 :: 8 :: 10 :: qTail j) 0
      (4 :: 5 :: 4 :: 5 :: (rTail j).map Fin.val)
    exact ⟨0, by decide, 0, by decide, 0, by decide, 0, by decide, ih⟩
private theorem second_tail_path (j : Nat) :
    Path (rTail j) 1 ((tTail j).map Fin.val) := by
  induction j with
  | zero =>
    change Path [8, 15, 3, 13] 1 [14, 7, 1, 16]
    exact ⟨2, by decide, 0, by decide, 1, by decide, 3, by decide, rfl⟩
  | succ j ih =>
    change Path (4 :: 5 :: 4 :: 5 :: rTail j) 1
      (12 :: 2 :: 2 :: 2 :: (tTail j).map Fin.val)
    exact ⟨2, by decide, 0, by decide, 0, by decide, 1, by decide, ih⟩
private theorem third_tail_path (j : Nat) :
    Path (tTail j) 0 ((uTail j).map Fin.val) := by
  induction j with
  | zero =>
    change Path [14, 7, 1, 16] 0 [7, 3, 10, 17]
    exact ⟨0, by decide, 1, by decide, 3, by decide, 3, by decide, rfl⟩
  | succ j ih =>
    change Path (12 :: 2 :: 2 :: 2 :: tTail j) 0
      (6 :: 1 :: 1 :: 1 :: (uTail j).map Fin.val)
    exact ⟨0, by decide, 0, by decide, 0, by decide, 0, by decide, ih⟩

theorem triple_paths (j : Nat) :
    Path (qHalf j) 0 ((rHalf j).map Fin.val) ∧
    Path (rHalf j) 0 ((tHalf j).map Fin.val) ∧
    Path (tHalf j) 0 ((uHalf j).map Fin.val) := by
  exact ⟨⟨0, by decide, first_tail_path j⟩,
    ⟨1, by decide, second_tail_path j⟩,
    ⟨0, by decide, third_tail_path j⟩⟩

theorem actual_triple (j : Nat) :
    ActualFiber (qHalf j) ((rHalf j).map Fin.val) ∧
    ActualFiber (rHalf j) ((tHalf j).map Fin.val) ∧
    ActualFiber (tHalf j) ((uHalf j).map Fin.val) := by
  obtain ⟨hqr, hrt, htu⟩ := triple_paths j
  exact ⟨realizes_actual _ _ (path_realizes _ _ _ hqr),
    realizes_actual _ _ (path_realizes _ _ _ hrt),
    realizes_actual _ _ (path_realizes _ _ _ htu)⟩

theorem canonical_triple (j : Nat) :
    (rHalf j).map Fin.val ∈ canonicalPreimages (qHalf j) ∧
    (tHalf j).map Fin.val ∈ canonicalPreimages (rHalf j) ∧
    (uHalf j).map Fin.val ∈ canonicalPreimages (tHalf j) := by
  obtain ⟨hqr, hrt, htu⟩ := actual_triple j
  exact ⟨(canonical_membership _ _).mpr ⟨hqr, by change (0 : Nat) < 5; decide⟩,
    (canonical_membership _ _).mpr ⟨hrt, by simp [tHalf]⟩,
    (canonical_membership _ _).mpr ⟨htu, by simp [uHalf]⟩⟩

theorem third_inverse_not_small (j : Nat) :
    ∃ x ∈ (uHalf j).map Fin.val, 9 < x := by
  have hm : (17 : Symbol) ∈ uTail j := by
    induction j with
    | zero => decide
    | succ j ih => simp [uTail, ih]
  refine ⟨17, ?_, by decide⟩
  have hm' : 17 ∈ (uTail j).map Fin.val :=
    List.mem_map.mpr ⟨17, hm, rfl⟩
  exact List.mem_cons_of_mem _ hm'

theorem same_width (j : Nat) :
    (mirror ((qHalf j).map Fin.val)).length = 8*j+10 ∧
    (mirror ((rHalf j).map Fin.val)).length = 8*j+10 ∧
    (mirror ((tHalf j).map Fin.val)).length = 8*j+10 ∧
    (mirror ((uHalf j).map Fin.val)).length = 8*j+10 := by
  have h : (qTail j).length = 4*j+4 ∧ (rTail j).length = 4*j+4 ∧
      (tTail j).length = 4*j+4 ∧ (uTail j).length = 4*j+4 := by
    induction j with
    | zero => decide
    | succ j ih =>
      obtain ⟨hq, hr, ht, hu⟩ := ih
      simp only [qTail, rTail, tTail, uTail, List.length_cons, hq, hr, ht, hu]
      omega
  obtain ⟨hq, hr, ht, hu⟩ := h
  simp only [mirror, List.length_append, List.length_reverse, List.length_map,
    qHalf, rHalf, tHalf, uHalf, List.length_cons, hq, hr, ht, hu]
  omega

#print axioms triple_paths
#print axioms actual_triple
#print axioms canonical_triple
#print axioms third_inverse_not_small
#print axioms same_width
end P196.Actual196NongrowthAdjacency.NongrowthPredecessorCycle

import P196.Direct196Nongrowth.ElevenGrandparentGrowth

/-!
SOURCE_ONLY_UNCOMPILED.
Only two new complete inverse rows are checked here. The old three middle-root
rows and their actual-age theorem are reused through the public export.
All canonical witnesses belong to the SAME numeric orbit. This module does
not change any retained growing alternative or assert occurrence of a root.
-/
namespace P196.Direct196Nongrowth.BoundaryFourInverseRows
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

def boundaryRoots : List Word := [[4,18,0,10,0],[4,18,5,0,5]]

theorem first_complete_row :
    SevenColumn.prefixPredecessors [4,18,0,10,0] = [[2,9,0,5,0]] := by
  decide

theorem second_complete_row :
    SevenColumn.prefixPredecessors [4,18,5,0,5] = [[2,9,2,10,2]] := by
  decide

private theorem predecessor_is_middle (p q : Word)
    (hp : p ∈ boundaryRoots) (hq : q ∈ SevenColumn.prefixPredecessors p) :
    q ∈ ElevenGrandparentGrowth.middleRoots := by
  have hcases : p = [4,18,0,10,0] ∨ p = [4,18,5,0,5] := by
    simpa only [boundaryRoots, List.mem_cons, List.mem_singleton] using hp
  rcases hcases with rfl | rfl
  · rw [first_complete_row] at hq
    have heq := List.mem_singleton.mp hq
    rw [heq]
    decide
  · rw [second_complete_row] at hq
    have heq := List.mem_singleton.mp hq
    rw [heq]
    decide

private theorem two_root_width (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (hroot : wordPrefix q 5 ∈ boundaryRoots) : 7 ≤ L := by
  have hcases : wordPrefix q 5 = [4,18,0,10,0] ∨
      wordPrefix q 5 = [4,18,5,0,5] := by
    simpa only [boundaryRoots, List.mem_cons, List.mem_singleton] using hroot
  have hbounds : q 1 = 18 ∧ q 3 ≤ 10 ∧ q 4 ≤ 5 := by
    rcases hcases with hfirst | hsecond
    · have h1 : q 1 = 18 := congrArg (fun xs : List Nat => xs.getD 1 0) hfirst
      have h3 : q 3 = 10 := congrArg (fun xs : List Nat => xs.getD 3 0) hfirst
      have h4 : q 4 = 0 := congrArg (fun xs : List Nat => xs.getD 4 0) hfirst
      exact ⟨h1, by omega, by omega⟩
    · have h1 : q 1 = 18 := congrArg (fun xs : List Nat => xs.getD 1 0) hsecond
      have h3 : q 3 = 0 := congrArg (fun xs : List Nat => xs.getD 3 0) hsecond
      have h4 : q 4 = 5 := congrArg (fun xs : List Nat => xs.getD 4 0) hsecond
      exact ⟨h1, by omega, by omega⟩
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hs := ha.2.2.2.1 1 (by omega)
    have hwidths : L = 5 ∨ L = 6 := by omega
    rcases hwidths with hfive | hsix
    · have heq : q 1 = q 3 := by simpa only [hfive] using hs
      omega
    · have heq : q 1 = q 4 := by simpa only [hsix] using hs
      omega

theorem numeric_after_three_no_new_four_parent
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ boundaryRoots) := by
  intro hroot
  have hAdm := NormalizationBridge.canonical_admissible (orbit n t) d L hd
  have hL7 := two_root_width (columnSum d L) L hAdm hL hroot
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  let q : Nat → Nat := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n (t-1)) e q W he
    (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) f d (nextWidth q W) L hf hdStep
  have hW6 : 6 ≤ W := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix :
      wordPrefix (nextColumns q W) 5 = wordPrefix (columnSum d L) 5 := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
        nextColumns q W 3,nextColumns q W 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega)]
  have hmem : wordPrefix q 5 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 5) := by
    rw [← hprefix]
    exact actual_mem_prefixPredecessors q W 5
      (NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he)
      (by decide) (by omega)
  have hmiddle := predecessor_is_middle (wordPrefix (columnSum d L) 5)
    (wordPrefix q 5) hroot hmem
  exact (ElevenGrandparentGrowth.numeric_after_two_no_middle_export
    n (t-1) hn (by omega) e W he (by omega)) hmiddle

#print axioms first_complete_row
#print axioms second_complete_row
#print axioms numeric_after_three_no_new_four_parent
end P196.Direct196Nongrowth.BoundaryFourInverseRows

import P196.Agent117P2641.Agent124FastPred

/-!
# Exact one-step inverse of the B zero-gap family

The gap length is arbitrary.  The follower is retained: the zero follower
has no compatible predecessor, while the eleven follower has one exact
compatible prefix.  These are statements about the existing fixed-width
prefix relation, not full-word realizability or a uniform ancestry bound.
-/
namespace Direct196Overflow.ZeroGapB

open SevenColumn Agent124.FastPred

set_option Elab.async false

def target (m b : Nat) : List Nat :=
  11 :: 11 :: (List.replicate m 0 ++ [11,b])

def source (m : Nat) : List Nat :=
  5 :: 15 :: (List.replicate m 9 ++ [15,5])

private theorem no_front (p : List Nat) :
    noPred2 (11 :: 11 :: p) 0 0 =
      (noPred2 p 1 1).map (fun s => 5 :: 15 :: s) := by
  simp [noPred2, noOK, noCandidate, Nat.blt, Nat.ble, Nat.beq, List.map_map, Function.comp_def]

private theorem no_zero (p : List Nat) :
    noPred2 (0 :: p) 1 1 =
      (noPred2 p 1 1).map (fun s => 9 :: s) := by
  simp [noPred2, noOK, noCandidate, Nat.blt, Nat.ble, Nat.beq]

private theorem no_run (m : Nat) (p : List Nat) :
    noPred2 (List.replicate m 0 ++ p) 1 1 =
      (noPred2 p 1 1).map (fun s => List.replicate m 9 ++ s) := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp [List.replicate_succ, no_zero, ih, List.map_map, Function.comp_def]

private theorem no_tail_zero : noPred2 [11,0] 1 1 = [] := by
  decide +kernel

private theorem no_tail_eleven : noPred2 [11,11] 1 1 = [[15,5]] := by
  decide +kernel

/-- Exact FastPred lists for every gap length, with both binary followers. -/
theorem predecessors (m : Nat) :
    pred2 (target m 0) = [] ∧
      pred2 (target m 11) = [source m] := by
  have hz : noPred2 (target m 0) 0 0 = [] := by
    simp only [target, no_front, no_run, no_tail_zero, List.map_nil]
  have he : noPred2 (target m 11) 0 0 = [source m] := by
    simp [target, source, no_front, no_run, no_tail_eleven]
  constructor
  · exact congrArg (fun rows => rows.filter headPos ++ ovPred2 (target m 0)) hz
  · exact congrArg (fun rows => rows.filter headPos ++ ovPred2 (target m 11)) he

private theorem run_equations (m : Nat) :
    NoOverflow (List.replicate m 0 ++ [11,11])
      (List.replicate m 9 ++ [15,5]) 1 1 := by
  induction m with
  | zero =>
      change NoOverflow [11,11] [15,5] 1 1
      refine NoOverflow.cons (z := 0) (by decide) (by decide)
        (by decide) (by decide) ?_
      change NoOverflow [11] [5] 1 0
      refine NoOverflow.cons (z := 0) (by decide) (by decide)
        (by decide) (by decide) ?_
      exact NoOverflow.nil 0 0
  | succ m ih =>
      have h : NoOverflow (0 :: (List.replicate m 0 ++ [11,11]))
          (9 :: (List.replicate m 9 ++ [15,5])) 1 1 :=
        NoOverflow.cons (z := 1) (by decide) (by decide)
          (by decide) (by decide) ih
      simpa [List.replicate_succ] using h

private theorem source_compatible (m : Nat) :
    LongCompatible (target m 11) (source m) := by
  apply LongCompatible.noOverflow (show 0 < 5 by decide)
  change NoOverflow (11 :: 11 :: (List.replicate m 0 ++ [11,11]))
    (5 :: 15 :: (List.replicate m 9 ++ [15,5])) 0 0
  refine NoOverflow.cons (z := 1) (by decide) (by decide)
    (by decide) (by decide) ?_
  change NoOverflow (11 :: (List.replicate m 0 ++ [11,11]))
    (15 :: (List.replicate m 9 ++ [15,5])) 0 1
  refine NoOverflow.cons (z := 1) (by decide) (by decide)
    (by decide) (by decide) ?_
  exact run_equations m

/-- Semantic exclusion and uniqueness in the original complete prefix relation.
The reverse implication is a constructed compatible prefix, not an assertion
that arbitrary local carry choices lift to one ordinary orbit. -/
theorem compatible (m : Nat) (s : List Nat) :
    (¬ LongCompatible (target m 0) s) ∧
      (LongCompatible (target m 11) s ↔ s = source m) := by
  constructor
  · intro h
    have hm := longCompatible_mem_pred2 h
    rw [(predecessors m).1] at hm
    simpa using hm
  · constructor
    · intro h
      have hm := longCompatible_mem_pred2 h
      rw [(predecessors m).2] at hm
      exact List.mem_singleton.mp hm
    · intro h
      subst s
      exact source_compatible m

#print axioms predecessors
#print axioms compatible

end Direct196Overflow.ZeroGapB


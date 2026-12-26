import P196.Agent117P2641.Agent124FastPred

/-! Exact arbitrary-gap inverse identities for the A family. These concern
the existing prefix relation; no ordinary ancestry bound is asserted. -/
namespace Direct196Overflow.ZeroGapA
open SevenColumn Agent124.FastPred
set_option Elab.async false

def target (m b : Nat) : List Nat :=
  11 :: 0 :: 11 :: (List.replicate m 0 ++ [11,b])

def source (m a : Nat) : List Nat :=
  5 :: 10 :: 5 :: (List.replicate m 0 ++ [5,a])

private theorem no_front (p : List Nat) :
    noPred2 (11 :: 0 :: 11 :: p) 0 0 =
      (noPred2 p 0 0).map (fun s => 5 :: 10 :: 5 :: s) := by
  simp [noPred2, noOK, noCandidate, Nat.blt, Nat.ble, Nat.beq, List.map_map, Function.comp_def]

private theorem no_zero (p : List Nat) :
    noPred2 (0 :: p) 0 0 = (noPred2 p 0 0).map (fun s => 0 :: s) := by
  simp [noPred2, noOK, noCandidate, Nat.blt, Nat.ble, Nat.beq]

theorem no_run (m : Nat) (p : List Nat) :
    noPred2 (List.replicate m 0 ++ p) 0 0 =
      (noPred2 p 0 0).map (fun s => List.replicate m 0 ++ s) := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp [List.replicate_succ, no_zero, ih, List.map_map, Function.comp_def]

private theorem no_tail_zero : noPred2 [11,0] 0 0 = [[5,10]] := by
  decide +kernel

private theorem no_tail_eleven : noPred2 [11,11] 0 0 = [[5,15]] := by
  decide +kernel

/-- Exact predecessor lists for both followers and every zero-gap length. -/
theorem predecessors (m : Nat) :
    pred2 (target m 0) = [source m 10] ∧
      pred2 (target m 11) = [source m 15] := by
  have hz : noPred2 (target m 0) 0 0 = [source m 10] := by
    simp [target, source, no_front, no_run, no_tail_zero]
  have he : noPred2 (target m 11) 0 0 = [source m 15] := by
    simp [target, source, no_front, no_run, no_tail_eleven]
  constructor
  · exact congrArg (fun rows => rows.filter headPos ++ ovPred2 (target m 0)) hz
  · exact congrArg (fun rows => rows.filter headPos ++ ovPred2 (target m 11)) he

private theorem run_equations (m : Nat) {p s : List Nat}
    (h : NoOverflow p s 0 0) :
    NoOverflow (List.replicate m 0 ++ p) (List.replicate m 0 ++ s) 0 0 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
      have hh : NoOverflow (0 :: (List.replicate m 0 ++ p))
          (0 :: (List.replicate m 0 ++ s)) 0 0 :=
        NoOverflow.cons (z := 0) (by decide) (by decide)
          (by decide) (by decide) ih
      simpa [List.replicate_succ] using hh

private theorem prefix_compatible (m a b : Nat)
    (h : NoOverflow [11,b] [5,a] 0 0) :
    LongCompatible (target m b) (source m a) := by
  apply LongCompatible.noOverflow (show 0 < 5 by decide)
  change NoOverflow (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11,b]))
    (5 :: 10 :: 5 :: (List.replicate m 0 ++ [5,a])) 0 0
  refine NoOverflow.cons (z := 1) (by decide) (by decide)
    (by decide) (by decide) ?_
  change NoOverflow (0 :: 11 :: (List.replicate m 0 ++ [11,b]))
    (10 :: 5 :: (List.replicate m 0 ++ [5,a])) 0 1
  refine NoOverflow.cons (z := 0) (by decide) (by decide)
    (by decide) (by decide) ?_
  change NoOverflow (11 :: (List.replicate m 0 ++ [11,b]))
    (5 :: (List.replicate m 0 ++ [5,a])) 1 0
  refine NoOverflow.cons (z := 0) (by decide) (by decide)
    (by decide) (by decide) ?_
  exact run_equations m h

private theorem tail_zero : NoOverflow [11,0] [5,10] 0 0 := by
  refine NoOverflow.cons (z := 1) (by decide) (by decide)
    (by decide) (by decide) ?_
  change NoOverflow [0] [10] 0 1
  refine NoOverflow.cons (z := 0) (by decide) (by decide)
    (by decide) (by decide) ?_
  exact NoOverflow.nil 1 0

private theorem tail_eleven : NoOverflow [11,11] [5,15] 0 0 := by
  refine NoOverflow.cons (z := 1) (by decide) (by decide)
    (by decide) (by decide) ?_
  change NoOverflow [11] [15] 0 1
  refine NoOverflow.cons (z := 1) (by decide) (by decide)
    (by decide) (by decide) ?_
  exact NoOverflow.nil 1 1

/-- The semantic equivalences construct their reverse directions explicitly. -/
theorem compatible (m : Nat) (s : List Nat) :
    (LongCompatible (target m 0) s ↔ s = source m 10) ∧
      (LongCompatible (target m 11) s ↔ s = source m 15) := by
  constructor
  · constructor
    · intro h
      have hm := longCompatible_mem_pred2 h
      rw [(predecessors m).1] at hm
      exact List.mem_singleton.mp hm
    · intro h
      subst s
      exact prefix_compatible m 10 0 tail_zero
  · constructor
    · intro h
      have hm := longCompatible_mem_pred2 h
      rw [(predecessors m).2] at hm
      exact List.mem_singleton.mp hm
    · intro h
      subst s
      exact prefix_compatible m 15 11 tail_eleven

#print axioms predecessors
#print axioms compatible
end Direct196Overflow.ZeroGapA

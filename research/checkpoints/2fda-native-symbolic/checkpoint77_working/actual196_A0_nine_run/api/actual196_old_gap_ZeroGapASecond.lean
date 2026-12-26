import P196.Direct196Overflow.ZeroGapA

/-! Exact second A inverse for every gap length. Zero runs and nine runs
remain symbolic. This is a complete finite list of parameterized prefix
families, without a full-word existence or ancestry-bound assertion. -/
namespace Direct196Overflow.ZeroGapASecond
open SevenColumn Agent124.FastPred
set_option Elab.async false

def join (front : List Nat) (m c : Nat) (tail : List Nat) : List Nat :=
  front ++ List.replicate m c ++ tail

def rowsZero (m : Nat) : List (List Nat) :=
  [join [2,15,2] m 0 [2,15]] ++
  ([[5,5],[5,14],[14,5],[14,14]].map (join [14,5,0] m 0)) ++
  ([[5,5],[5,14],[14,5],[14,14]].map (join [14,14,0] m 0)) ++
  ([[14,5],[14,14]].map (join [14,14,9] m 9))

def rowsEleven (m : Nat) : List (List Nat) :=
  [join [2,15,2] m 0 [2,17],
   join [14,5,0] m 0 [5,9],
   join [14,14,0] m 0 [5,9]]

private theorem no_front (p : List Nat) :
    noPred2 (5 :: 10 :: 5 :: p) 0 0 =
      (noPred2 p 0 0).map (fun w => 2 :: 15 :: 2 :: w) := by
  simp [noPred2, noOK, noCandidate, Nat.blt, Nat.ble, Nat.beq, List.map_map, Function.comp_def]

private theorem overflow_dead (p : List Nat) :
    ovTailPred2 p 10 1 0 = [] := by
  cases p <;> simp [ovTailPred2, ovOK, Nat.blt, Nat.ble, Nat.beq]

private theorem overflow_front (p : List Nat) :
    ovPred2 (5 :: 10 :: 5 :: p) =
      (ovTailPred2 p 0 0 0).map (fun w => 14 :: 5 :: 0 :: w) ++
      (ovTailPred2 p 0 0 0).map (fun w => 14 :: 14 :: 0 :: w) ++
      (ovTailPred2 p 9 1 1).map (fun w => 14 :: 14 :: 9 :: w) := by
  simp [ovPred2, ovTailPred2, ovOK, Nat.blt, Nat.ble, Nat.beq, overflowFirst, overflowCandidate,
    overflow_dead, List.map_map, List.map_append, Function.comp_def,
    List.append_assoc]

private theorem overflow_zero (p : List Nat) :
    ovTailPred2 (0 :: p) 0 0 0 =
      (ovTailPred2 p 0 0 0).map (fun w => 0 :: w) := by
  simp [ovTailPred2, ovOK, Nat.blt, Nat.ble, Nat.beq, overflowCandidate, overflow_dead]

private theorem overflow_nine (p : List Nat) :
    ovTailPred2 (0 :: p) 9 1 1 =
      (ovTailPred2 p 9 1 1).map (fun w => 9 :: w) := by
  simp [ovTailPred2, ovOK, Nat.blt, Nat.ble, Nat.beq, overflowCandidate]

private theorem overflow_runs (m : Nat) (p : List Nat) :
    ovTailPred2 (List.replicate m 0 ++ p) 0 0 0 =
      (ovTailPred2 p 0 0 0).map (fun w => List.replicate m 0 ++ w) ∧
    ovTailPred2 (List.replicate m 0 ++ p) 9 1 1 =
      (ovTailPred2 p 9 1 1).map (fun w => List.replicate m 9 ++ w) := by
  induction m with
  | zero => simp
  | succ m ih =>
      constructor
      · simp [List.replicate_succ, overflow_zero, ih.1,
          List.map_map, Function.comp_def]
      · simp [List.replicate_succ, overflow_nine, ih.2,
          List.map_map, Function.comp_def]

private theorem tails :
    noPred2 [5,10] 0 0 = [[2,15]] ∧
    noPred2 [5,15] 0 0 = [[2,17]] ∧
    ovTailPred2 [5,10] 0 0 0 = [[5,5],[5,14],[14,5],[14,14]] ∧
    ovTailPred2 [5,15] 0 0 0 = [[5,9]] ∧
    ovTailPred2 [5,10] 9 1 1 = [[14,5],[14,14]] ∧
    ovTailPred2 [5,15] 9 1 1 = [] := by
  decide +kernel

/-- Complete symbolic list: eleven families for follower zero, three for
follower eleven. Each expression is valid for every natural gap length. -/
theorem predecessors (m : Nat) :
    pred2 (ZeroGapA.source m 10) = rowsZero m ∧
    pred2 (ZeroGapA.source m 15) = rowsEleven m := by
  rcases tails with ⟨hn0,hn1,ho0,ho1,ho9,ho9e⟩
  constructor
  · simp [pred2, ZeroGapA.source, no_front, ZeroGapA.no_run,
      overflow_front, (overflow_runs m [5,10]).1,
      (overflow_runs m [5,10]).2, hn0,ho0,ho9,
      rowsZero, join, headPos, List.map_map, Function.comp_def,
      List.append_assoc]
  · simp [pred2, ZeroGapA.source, no_front, ZeroGapA.no_run,
      overflow_front, (overflow_runs m [5,15]).1,
      (overflow_runs m [5,15]).2, hn1,ho1,ho9e,
      rowsEleven, join, headPos, List.map_map, Function.comp_def,
      List.append_assoc]

/-- Necessary second-predecessor alternatives in the original relation. -/
theorem compatible_mem (m : Nat) (p : List Nat) :
    (LongCompatible (ZeroGapA.source m 10) p → p ∈ rowsZero m) ∧
    (LongCompatible (ZeroGapA.source m 15) p → p ∈ rowsEleven m) := by
  constructor
  · intro h
    have hm := longCompatible_mem_pred2 h
    simpa only [(predecessors m).1] using hm
  · intro h
    have hm := longCompatible_mem_pred2 h
    simpa only [(predecessors m).2] using hm

#print axioms predecessors
#print axioms compatible_mem
end Direct196Overflow.ZeroGapASecond

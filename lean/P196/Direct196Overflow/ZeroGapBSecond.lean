import P196.Direct196Overflow.ZeroGapB

/-!
# Symbolic second inverse of the B zero-gap family

The four carry states below describe the complete inverse of the arbitrary
nine run. The fixed beginning and ending columns are retained. No gap length
is sampled, and no full-word centre condition or ordinary ancestry bound is
asserted. Related paper-level nine-run graphs were recorded in
PRO-R12-c-b164 (issue481/comment6570870454), with a different full-word
terminal contract; this module proves its stated prefix relation in Lean.
-/
namespace Direct196Overflow.ZeroGapBSecond

open SevenColumn Agent124.FastPred

set_option Elab.async false

inductive State
  | s00 | s01 | s11 | s10
  deriving DecidableEq

def low : State → Nat
  | .s00 | .s01 => 0
  | .s11 | .s10 => 1

def high : State → Nat
  | .s00 | .s10 => 0
  | .s01 | .s11 => 1

/-- Each pair records an emitted source coefficient and the next carry state. -/
def edges : State → List (Nat × State)
  | .s00 => [(4,.s01)]
  | .s01 => [(9,.s01),(14,.s11)]
  | .s11 => [(14,.s10)]
  | .s10 => [(4,.s00),(9,.s10)]

/-- Source coefficients forced by the final target symbols [15,5]. -/
def suffix : State → List Nat
  | .s00 => [7,12]
  | .s01 => [17,12]
  | .s11 => [17,2]
  | .s10 => [7,2]

/-- Exactly m nine transitions followed by the fixed terminal suffix. -/
def language : Nat → State → List (List Nat)
  | 0, s => [suffix s]
  | m+1, s => (edges s).flatMap fun e =>
      (language m e.2).map (fun w => e.1 :: w)

private theorem high_lt_two (s : State) : high s < 2 := by
  cases s <;> decide

private theorem edges_checked (s : State) :
    (edges s).all (fun e =>
      noOK 9 (low s) (high s) e.1 (low e.2) (high e.2)) = true := by
  cases s <;> decide +kernel

private theorem tail_equations (s : State) :
    NoOverflow [15,5] (suffix s) (low s) (high s) := by
  apply fastNoOverflowPred_mem
  cases s <;> decide +kernel

private theorem no_run_eq (m : Nat) (s : State) :
    noPred2 (List.replicate m 9 ++ [15,5]) (low s) (high s) =
      language m s := by
  induction m generalizing s with
  | zero => cases s <;> decide +kernel
  | succ m ih =>
      have h00 := ih State.s00
      have h01 := ih State.s01
      have h11 := ih State.s11
      have h10 := ih State.s10
      simp only [low,high] at h00 h01 h11 h10
      cases s <;>
        simp [List.replicate_succ, noPred2, noOK, noCandidate, Nat.blt, Nat.ble, Nat.beq,
          low, high, language, edges, h00, h01, h11, h10]

private theorem no_front (p : List Nat) :
    noPred2 (5 :: 15 :: p) 0 0 =
      (noPred2 p 1 1).map (fun w => 2 :: 17 :: w) := by
  simp [noPred2, noOK, noCandidate, Nat.blt, Nat.ble, Nat.beq, List.map_map, Function.comp_def]

private theorem overflow_front (p : List Nat) :
    ovPred2 (5 :: 15 :: p) = [] := by
  simp [ovPred2, ovTailPred2, ovOK, overflowFirst, overflowCandidate, Nat.blt, Nat.ble, Nat.beq]

private theorem filter_front (rows : List (List Nat)) :
    (rows.map (fun w => 2 :: 17 :: w)).filter headPos =
      rows.map (fun w => 2 :: 17 :: w) := by
  induction rows with
  | nil => rfl
  | cons w rows ih => simp [headPos, Nat.blt, Nat.ble, Nat.beq, ih]

/-- Exact symbolic predecessor list for every gap length. -/
theorem predecessors (m : Nat) :
    pred2 (ZeroGapB.source m) =
      (language m State.s11).map (fun w => 2 :: 17 :: w) := by
  have hr := no_run_eq m State.s11
  change noPred2 (List.replicate m 9 ++ [15,5]) 1 1 =
    language m State.s11 at hr
  have he : noPred2 (ZeroGapB.source m) 0 0 =
      (language m State.s11).map (fun w => 2 :: 17 :: w) := by
    change noPred2 (5 :: 15 :: (List.replicate m 9 ++ [15,5])) 0 0 = _
    rw [no_front]
    exact congrArg (fun rows : List (List Nat) =>
      rows.map (fun w => 2 :: 17 :: w)) hr
  have ho : ovPred2 (ZeroGapB.source m) = [] :=
    overflow_front (List.replicate m 9 ++ [15,5])
  simpa only [pred2, he, ho, List.append_nil] using
    filter_front (language m State.s11)

/-- Every accepted symbolic run satisfies the actual local carry equations.
This supplies soundness without assuming a converse for the fast enumerator. -/
theorem language_sound (m : Nat) (s : State) (w : List Nat)
    (hw : w ∈ language m s) :
    NoOverflow (List.replicate m 9 ++ [15,5]) w (low s) (high s) := by
  induction m generalizing s w with
  | zero =>
      change w ∈ [suffix s] at hw
      have he := List.mem_singleton.mp hw
      subst w
      exact tail_equations s
  | succ m ih =>
      change w ∈ (edges s).flatMap (fun e =>
        (language m e.2).map (fun v => e.1 :: v)) at hw
      obtain ⟨e, he, hw⟩ := List.mem_flatMap.mp hw
      rcases e with ⟨a,t⟩
      obtain ⟨v, hv, hw⟩ := List.mem_map.mp hw
      subst w
      have hg := (List.all_eq_true.mp (edges_checked s)) (a,t) he
      change noOK 9 (low s) (high s) a (low t) (high t) = true at hg
      simp only [noOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hg
      rcases hg with ⟨⟨⟨ha,hlo⟩,hhi⟩,hem⟩
      have hlo' : SevenColumn.carry a (low s) = low t := hlo
      have ht := ih t v hv
      rw [←hlo'] at ht
      have hc := NoOverflow.cons (z := high t) ha (high_lt_two t) hhi hem ht
      simpa only [List.replicate_succ, List.cons_append] using hc

/-- Complete semantic classification of the second B inverse as a regular
nine-run language, including every switch between the four carry states. -/
theorem compatible (m : Nat) (p : List Nat) :
    LongCompatible (ZeroGapB.source m) p ↔
      ∃ w ∈ language m State.s11, p = 2 :: 17 :: w := by
  constructor
  · intro h
    have hm := longCompatible_mem_pred2 h
    rw [predecessors m] at hm
    obtain ⟨w, hw, he⟩ := List.mem_map.mp hm
    exact ⟨w, hw, he.symm⟩
  · rintro ⟨w,hw,rfl⟩
    apply LongCompatible.noOverflow (show 0 < 2 by decide)
    change NoOverflow (5 :: 15 :: (List.replicate m 9 ++ [15,5]))
      (2 :: 17 :: w) 0 0
    refine NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) ?_
    change NoOverflow (15 :: (List.replicate m 9 ++ [15,5]))
      (17 :: w) 0 1
    refine NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) ?_
    exact language_sound m State.s11 w hw

#print axioms predecessors
#print axioms language_sound
#print axioms compatible

end Direct196Overflow.ZeroGapBSecond


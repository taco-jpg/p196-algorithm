import P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFABoolean

/-! A semantic assignment to the original finite DFA arrays and sample-prefix
variables. Optional centers in Lean are doubled coefficients; slot v+1
represents the ordinary native center digit v. -/
namespace Agent104.DFASafety.NativeEncodingCompleteness
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def decodeCenter (slot : Fin 11) : Option Nat :=
  if slot.val = 0 then none else some (2 * (slot.val - 1))

theorem decodeCenter_valid (slot : Fin 11) :
    Encoding.CenterValid (decodeCenter slot) := by
  have hs := slot.isLt
  by_cases hz : slot.val = 0
  · simp [decodeCenter, hz, Encoding.CenterValid]
  · simp only [decodeCenter, if_neg hz, Encoding.CenterValid]
    constructor <;> omega

theorem decodeCenter_code (c : Option Nat) (hc : Encoding.CenterValid c) :
    decodeCenter ⟨Encoding.centerCode c, Encoding.centerCode_lt c hc⟩ = c := by
  cases c with
  | none => rfl
  | some v =>
      have he := hc.2
      have hn : v / 2 + 1 ≠ 0 := by omega
      have hv : 2 * (v / 2) = v := by omega
      simp only [decodeCenter, Encoding.centerCode, if_neg hn, Nat.add_sub_cancel]
      exact congrArg some hv

/-- The unique original transition target and the original eleven final slots. -/
def booleanOfDFA {N : Nat} (M : DFA N) : Encoding.BooleanDFA N where
  positive := M.positive
  d a q b := decide (M.step a q.val = b)
  f a slot := M.final a (decodeCenter slot)

theorem booleanOfDFA_oneHot {N : Nat} (M : DFA N) :
    (booleanOfDFA M).OneHot := by
  intro a q
  refine ⟨M.step a q.val, ?_, ?_⟩
  · simp [booleanOfDFA]
  · intro b hb
    change decide (M.step a q.val = b) = true at hb
    exact (of_decide_eq_true hb).symm

theorem booleanOfDFA_step {N : Nat} (M : DFA N)
    (a : Fin N) (q : Nat) (hq : q < 19) :
    (booleanOfDFA M).toDFA.step a q = M.step a q := by
  apply ((booleanOfDFA M).transition_iff (booleanOfDFA_oneHot M)
    a ⟨q, hq⟩ (M.step a q)).1
  simp [booleanOfDFA]

theorem booleanOfDFA_final {N : Nat} (M : DFA N)
    (a : Fin N) (c : Option Nat) (hc : Encoding.CenterValid c) :
    (booleanOfDFA M).toDFA.final a c = M.final a c := by
  rw [(booleanOfDFA M).toDFA_final_valid a c hc]
  change M.final a (decodeCenter ⟨Encoding.centerCode c,
    Encoding.centerCode_lt c hc⟩) = M.final a c
  rw [decodeCenter_code c hc]

theorem booleanOfDFA_run {N : Nat} (M : DFA N)
    (a : Fin N) (xs : List Nat) (hx : ∀ q ∈ xs, q < 19) :
    (booleanOfDFA M).toDFA.run a xs = M.run a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons q qs ih =>
      rw [DFA.run_cons, DFA.run_cons,
        booleanOfDFA_step M a q (hx q (by simp))]
      exact ih (M.step a q) (fun x h => hx x (List.mem_cons_of_mem q h))

theorem booleanOfDFA_accepts {N : Nat} (M : DFA N)
    (w : Word) (hw : ∀ q ∈ w.pairs, q < 19)
    (hc : Encoding.CenterValid w.center) :
    (booleanOfDFA M).toDFA.accepts w ↔ M.accepts w := by
  change (booleanOfDFA M).toDFA.final
    ((booleanOfDFA M).toDFA.run M.start w.pairs) w.center = true ↔ _
  rw [booleanOfDFA_run M M.start w.pairs hw,
    booleanOfDFA_final M (M.run M.start w.pairs) w.center hc]
  rfl

/-- The native sample-prefix transition implication under the actual DFA run. -/
theorem sample_prefix_transition {N : Nat} (M : DFA N)
    (xs : List Nat) (q : Nat) (a b : Fin N)
    (hs : M.run M.start xs = a) (hd : M.step a q = b) :
    M.run M.start (xs ++ [q]) = b := by
  rw [M.run_append, M.run_singleton, hs, hd]

/-- The two directions supply the two original sample-acceptance clauses. -/
theorem sample_acceptance_iff {N : Nat} (M : DFA N)
    (xs : List Nat) (slot : Fin 11) (a : Fin N)
    (hs : M.run M.start xs = a) :
    M.accepts ⟨xs, decodeCenter slot⟩ ↔ (booleanOfDFA M).f a slot = true := by
  change M.final (M.run M.start xs) (decodeCenter slot) = true ↔
    M.final a (decodeCenter slot) = true
  rw [hs]

#print axioms decodeCenter_valid
#print axioms decodeCenter_code
#print axioms booleanOfDFA_oneHot
#print axioms booleanOfDFA_step
#print axioms booleanOfDFA_final
#print axioms booleanOfDFA_run
#print axioms booleanOfDFA_accepts
#print axioms sample_prefix_transition
#print axioms sample_acceptance_iff
end Agent104.DFASafety.NativeEncodingCompleteness

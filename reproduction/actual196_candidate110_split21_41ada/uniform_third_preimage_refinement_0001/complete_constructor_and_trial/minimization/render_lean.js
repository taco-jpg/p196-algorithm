function renderThirdPreimageQuotientLean(state,result){
  if(result.status!=="COMPUTATIONAL_STABLE_OUTPUT_MASK_QUOTIENT")throw Error("Stable complete quotient required");
  const array=a=>"#["+a.join(", ")+"]";
  const rows=a=>"#[\n"+a.map(r=>"  "+array(r)).join(",\n")+"\n]";
  return `import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! Exact all-word output-mask equivalence for the newly constructed depth-three
saved-table automaton and its Moore quotient. This statement does not assert
an original physical-graph correspondence or a closed safe monitor for 196.
All literal arrays come from the completed constructor and new quotient only. -/
namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def originalStates : Nat := ${result.original_states}
def quotientStates : Nat := ${result.quotient_states}
def originalTransitions : Array (Array Nat) := ${rows(state.rows)}
def originalTerminalMasks : Array Nat := ${array(state.terminalMasks)}
def stateMap : Array Nat := ${array(result.state_map)}
def quotientTransitions : Array (Array Nat) := ${rows(result.transitions)}
def quotientTerminalMasks : Array Nat := ${array(result.terminal_masks)}

def mapState (s : Nat) : Nat := stateMap.getD s 0
def originalStep (s : Nat) (a : Fin 19) : Nat :=
  (originalTransitions.getD s #[]).getD a.val 0
def quotientStep (s : Nat) (a : Fin 19) : Nat :=
  (quotientTransitions.getD s #[]).getD a.val 0
def originalOutput (s : Nat) : Nat := originalTerminalMasks.getD s 0
def quotientOutput (s : Nat) : Nat := quotientTerminalMasks.getD s 0

def originalRun : Nat → List (Fin 19) → Nat
  | s, [] => s
  | s, a :: rest => originalRun (originalStep s a) rest

def quotientRun : Nat → List (Fin 19) → Nat
  | s, [] => s
  | s, a :: rest => quotientRun (quotientStep s a) rest

theorem transition_mask_certificate :
    ∀ s : Fin originalStates,
      mapState s.val < quotientStates ∧
      originalOutput s.val = quotientOutput (mapState s.val) ∧
      ∀ a : Fin 19,
        originalStep s.val a < originalStates ∧
        mapState (originalStep s.val a) = quotientStep (mapState s.val) a := by
  decide +kernel

private theorem run_equivalence (s : Nat) (hs : s < originalStates)
    (xs : List (Fin 19)) :
    originalRun s xs < originalStates ∧
    mapState (originalRun s xs) = quotientRun (mapState s) xs := by
  induction xs generalizing s with
  | nil => exact ⟨hs, rfl⟩
  | cons a xs ih =>
      have ht := (transition_mask_certificate ⟨s, hs⟩).2.2 a
      have hr := ih (s := originalStep s a) ht.1
      refine ⟨hr.1, ?_⟩
      change mapState (originalRun (originalStep s a) xs) =
        quotientRun (quotientStep (mapState s) a) xs
      rw [hr.2, ht.2]

/-- Exact agreement of all eleven terminal bits after every finite input word.
In particular, None and Some 0 are kept as different output slots. -/
theorem quotient_language_eq (xs : List (Fin 19)) :
    originalOutput (originalRun 0 xs) =
      quotientOutput (quotientRun (mapState 0) xs) := by
  have hr := run_equivalence 0 (by decide) xs
  have hm := (transition_mask_certificate ⟨originalRun 0 xs, hr.1⟩).2.1
  simpa only [hr.2] using hm

#print axioms transition_mask_certificate
#print axioms quotient_language_eq
end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
`;
}
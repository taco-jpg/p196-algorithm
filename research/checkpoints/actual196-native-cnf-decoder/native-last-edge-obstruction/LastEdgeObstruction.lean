import ActualPrefixSupply
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Fusion196.Forward
open FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The complete last projected input edge contains the previous compact
    state and the final coefficient. This is stronger than any family
    of selected-edge indicator observations; the output projected state
    is determined by these data. Terminal center is retained exactly. -/
def LastEdgeLanguage {N : Nat} (M : DFA N) : Prop :=
  ∀ (xs ys : List Nat) (q : Nat) (c : Option Nat),
    compact.run compact.start xs = compact.run compact.start ys →
    (M.accepts ⟨xs++[q],c⟩ ↔ M.accepts ⟨ys++[q],c⟩)

def LastEdgeStates {N : Nat} (M : DFA N) : Prop :=
  ∀ (xs ys : List Nat) (q : Nat),
    compact.run compact.start xs = compact.run compact.start ys →
    M.run M.start (xs++[q]) = M.run M.start (ys++[q])

theorem last_edge_state_language {N : Nat} (M : DFA N) (h : LastEdgeStates M) :
    LastEdgeLanguage M := by
  intro xs ys q c he
  unfold DFA.accepts
  change M.final (M.run M.start (xs++[q])) c = true ↔
    M.final (M.run M.start (ys++[q])) c = true
  rw [h xs ys q he]

theorem actual4_word : actualWord 4 = ⟨[4,11],some 14⟩ := by decide +kernel
theorem last_edge_prefix_alias : compact.run compact.start [4] = compact.run compact.start [1,0] := by decide +kernel

def qLastBad (i : Nat) : Nat :=
  if i=0 ∨ i=6 then 1 else if i=1 ∨ i=5 then 0 else if i=2 ∨ i=4 then 11 else 14

theorem qLastBad_adm : Admissible 7 qLastBad := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    have hh : i=3 := by omega
    subst i
    decide

theorem same_last_edge_bad_link : Link ⟨[1,0,11],some 14⟩ ⟨[2,1,3],some 10⟩ :=
  ⟨7,qLastBad,qLastBad_adm,by decide +kernel,by decide +kernel⟩

theorem same_last_edge_forbidden : ¬ learner54.accepts ⟨[2,1,3],some 10⟩ := by
  intro h
  have hn : learner54.final (learner54.run learner54.start [2,1,3]) (some 10) = false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)

/-- EVERY head-history or local split family whose language depends only
    on the complete final projected edge (and center) fails. Arbitrary
    refined budgets, arbitrary decoration of states, no bound on the
    number of selected last-edge indicators. This is still not every DFA. -/
theorem no_last_edge_language_repair {N : Nat} (M : DFA N) (hobs : LastEdgeLanguage M) :
    checkSparseRepair M = false := by
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have ha := actual_accepts_every M h.1 h.2.1 4
    rw [actual4_word] at ha
    have hv : M.accepts ⟨[1,0,11],some 14⟩ :=
      (hobs [4] [1,0] 11 (some 14) last_edge_prefix_alias).1 ha
    have hb : M.accepts ⟨[2,1,3],some 10⟩ :=
      ((image_inclusion M).2 ⟨h.1,h.2.1⟩) _ ((exact_image M _).2 (Or.inr ⟨_,hv,same_last_edge_bad_link⟩))
    exact False.elim (same_last_edge_forbidden ((learner_maximal M).1 h.2.2 _ hb))

theorem no_last_edge_states_repair {N : Nat} (M : DFA N) (hobs : LastEdgeStates M) :
    checkSparseRepair M = false :=
  no_last_edge_language_repair M (last_edge_state_language M hobs)

#print axioms last_edge_state_language
#print axioms actual4_word
#print axioms last_edge_prefix_alias
#print axioms qLastBad_adm
#print axioms same_last_edge_bad_link
#print axioms same_last_edge_forbidden
#print axioms no_last_edge_language_repair
#print axioms no_last_edge_states_repair
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data

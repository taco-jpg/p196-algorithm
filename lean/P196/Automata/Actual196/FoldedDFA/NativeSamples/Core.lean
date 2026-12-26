import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Certificate

/-! Provenance support for the already saved native sample catalog.
All numerical chains are supplied as finite data. This module extracts physical
edges from the existing checkers and reuses their original Closed/Safe meaning.
It introduces no new transition model or invariant witness. -/
namespace Agent104.DFASafety.NativeSamples
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Adjacent full-word edges of a stored chain. -/
def chainEdges (w : Word) : List Word → List (Word × Word)
  | [] => []
  | v :: vs => (w, v) :: chainEdges v vs

/-- Every edge checked by the existing bad-chain checker is an admissible
application of the original full-column update. -/
theorem badChain_edge (w : Word) (ws : List Word)
    (hcheck : checkBadChain w ws = true) (e : Word × Word)
    (he : e ∈ chainEdges w ws) :
    Ready e.1 ∧ stepWord e.1 = e.2 := by
  induction ws generalizing w with
  | nil => cases he
  | cons v vs ih =>
      simp only [checkBadChain, Bool.and_eq_true] at hcheck
      change e ∈ (w, v) :: chainEdges v vs at he
      rcases List.mem_cons.mp he with he | he
      · cases he
        exact ⟨of_decide_eq_true hcheck.1.1,
          of_decide_eq_true hcheck.1.2⟩
      · exact ih v hcheck.2 he

/-- The same extraction for the already checked positive chain. -/
theorem forwardChain_edge (w : Word) (ws : List Word)
    (hcheck : checkForwardChain w ws = true) (e : Word × Word)
    (he : e ∈ chainEdges w ws) :
    Ready e.1 ∧ stepWord e.1 = e.2 := by
  induction ws generalizing w with
  | nil => cases he
  | cons v vs ih =>
      simp only [checkForwardChain, Bool.and_eq_true] at hcheck
      change e ∈ (w, v) :: chainEdges v vs at he
      rcases List.mem_cons.mp he with he | he
      · cases he
        exact ⟨of_decide_eq_true hcheck.1.1,
          of_decide_eq_true hcheck.1.2⟩
      · exact ih v hcheck.2 he

/-- A finite collection of existing checked witnesses rejects all its
initial words under the original global closure and safety hypotheses. -/
theorem checked_rows_rejected {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (rows : List NegativeWitness)
    (hcheck : ∀ r ∈ rows, checkBadChain r.initial r.tail = true) :
    ∀ w ∈ rows.map (fun r => r.initial), ¬ M.accepts w := by
  intro w hw
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hw
  rw [← he]
  exact badChain_rejected M hc hs r.initial r.tail (hcheck r hr)

/-- A checked physical edge is respected by the original Closed predicate. -/
theorem physical_edge_respected {N : Nat} (M : DFA N) (hc : Closed M)
    (e : Word × Word) (he : Ready e.1 ∧ stepWord e.1 = e.2) :
    M.accepts e.1 → M.accepts e.2 := by
  intro ha
  rw [← he.2]
  exact ready_step_accepted M hc he.1 ha

#print axioms badChain_edge
#print axioms forwardChain_edge
#print axioms checked_rows_rejected
#print axioms physical_edge_respected
end Agent104.DFASafety.NativeSamples

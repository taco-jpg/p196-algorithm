import P196.FoldedDFAMonitor.NativeSamples.Core

/-! Shared finite suffixes for the exact saved22 core. A parent index is
strictly earlier than its child. Every edge uses the original full-word
column update; terminal rows use the already established bad-chain checker.
Previously verified words are premises, so their transitions are not replayed. -/
namespace Agent104.DFASafety.Native22CoreFacts
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def EntryValid (word : Nat → Word) (i : Nat) (parent : Option Nat) : Prop :=
  match parent with
  | none => checkBadChain (word i) [] = true
  | some j => j < i ∧ Ready (word i) ∧ stepWord (word i) = word j

instance (word : Nat → Word) (i : Nat) (parent : Option Nat) :
    Decidable (EntryValid word i parent) := by
  cases parent <;> unfold EntryValid <;> infer_instance

/-- Reject a finite graph by induction on its explicit parent order.
Only its new edges and forbidden leaves require finite checking. -/
theorem checked_entries_rejected {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (word : Nat → Word) (parent : Nat → Option Nat) (base total : Nat)
    (hbase : ∀ i, i < base → ¬ M.accepts (word i))
    (hvalid : ∀ i, base ≤ i → i < total → EntryValid word i (parent i)) :
    ∀ i, i < total → ¬ M.accepts (word i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hb : i < base
    · exact hbase i hb
    · have hv := hvalid i (by omega) hi
      cases hp : parent i with
      | none =>
        rw [hp] at hv
        exact badChain_rejected M hc hs (word i) [] hv
      | some j =>
        rw [hp] at hv
        rcases hv with ⟨hj, hr, he⟩
        intro ha
        have hn := ready_step_accepted M hc hr ha
        rw [he] at hn
        exact ih j hj (by omega) hn

#print axioms checked_entries_rejected
end Agent104.DFASafety.Native22CoreFacts

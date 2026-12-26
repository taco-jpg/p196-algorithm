import P196.Automata.Actual196.FoldedDFA.NativeSamples.Core

/-! Shared suffixes of the already saved hosted negative chains.
The update and the meaning of Closed/Safe are the original ones.
Only finite evidence is composed; no invariant witness is asserted. -/
namespace Agent104.DFASafety.NativeContinuation
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Every intermediate word of an already checked bad chain is rejected.
This reuses the existing chain proof without checking its transitions again. -/
theorem badChain_all_rejected {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (w : Word) (ws : List Word)
    (hcheck : checkBadChain w ws = true) :
    ∀ v ∈ w :: ws, ¬ M.accepts v := by
  induction ws generalizing w with
  | nil =>
      intro v hv
      have hv' : v = w := by simpa only [List.mem_singleton] using hv
      subst v
      exact badChain_rejected M hc hs w [] hcheck
  | cons v vs ih =>
      have hparts := hcheck
      simp only [checkBadChain, Bool.and_eq_true] at hparts
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst z
        exact badChain_rejected M hc hs w (v :: vs) hcheck
      · exact ih v hparts.2 z hz

/-- A physical edge into any already rejected word rejects its source. -/
theorem rejected_predecessor {N : Nat} (M : DFA N) (hc : Closed M)
    {w v : Word} (hphysical : Ready w ∧ stepWord w = v)
    (hv : ¬ M.accepts v) : ¬ M.accepts w := by
  intro hw
  exact hv (NativeSamples.physical_edge_respected M hc (w, v) hphysical hw)

/-- A stored segment ending at a rejected word rejects its initial word.
Linear segments can therefore share a single checked suffix certificate. -/
theorem forwardChain_rejected {N : Nat} (M : DFA N) (hc : Closed M)
    (w : Word) (ws : List Word) (v : Word)
    (hcheck : checkForwardChain w ws = true) (hmem : v ∈ w :: ws)
    (hv : ¬ M.accepts v) : ¬ M.accepts w := by
  intro hw
  exact hv (forwardChain_accepted M hc w ws hcheck hw v hmem)

#print axioms badChain_all_rejected
#print axioms rejected_predecessor
#print axioms forwardChain_rejected
end Agent104.DFASafety.NativeContinuation

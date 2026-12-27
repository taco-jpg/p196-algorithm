import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! Proposed first finite certificate for the seven-row terminal segment
of the retired tuple32 witness. Bounded retained-source and repository
lookups found no matching supplier; no exhaustive novelty claim is made.
The accepted-side premise is explicit. This source is UNCOMPILED. -/
namespace Agent104.DFASafety.NativeRefinements.NineAliasTerminalChain0001
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def acceptedSide : Word := ⟨[4, 4, 7, 12, 8, 9, 8, 3, 4, 3, 9, 12, 11, 15, 15, 9, 9, 13, 9, 5, 6, 9, 13, 15], some 12⟩
def negativeInput : Word := ⟨[4, 4, 13, 9, 5, 15], some 12⟩
def negativeTail : List Word :=
  [⟨[8, 9, 6, 9, 12, 11], some 6⟩,
   ⟨[16, 18, 13, 9, 5, 3], some 14⟩,
   ⟨[7, 16, 13, 3, 15, 8, 8], none⟩,
   ⟨[15, 13, 7, 8, 10, 17, 16], none⟩,
   ⟨[6, 10, 11, 15, 9, 9, 15], some 14⟩,
   ⟨[13, 1, 4, 12, 0, 0, 12], some 10⟩,
   ⟨[4, 5, 5, 7, 3, 0, 3, 4], none⟩]

theorem negative_chain_checked :
    checkBadChain negativeInput negativeTail = true := by
  decide +kernel

theorem negative_rejected {N : Nat} (M : Agent107.FoldedDFA.DFA N)
    (hc : Closed M) (hs : Safe M) : ¬ M.accepts negativeInput :=
  badChain_rejected M hc hs negativeInput negativeTail negative_chain_checked

theorem necessary_separation {N : Nat} (M : Agent107.FoldedDFA.DFA N)
    (hc : Closed M) (hs : Safe M) (hp : M.accepts acceptedSide) :
    M.run M.start acceptedSide.pairs ≠ M.run M.start negativeInput.pairs := by
  exact common_suffix_distinguishes M acceptedSide.pairs negativeInput.pairs []
    (some 12) (by simpa [acceptedSide] using hp)
    (by simpa [negativeInput] using negative_rejected M hc hs)

#print axioms negative_chain_checked
#print axioms negative_rejected
#print axioms necessary_separation
end Agent104.DFASafety.NativeRefinements.NineAliasTerminalChain0001

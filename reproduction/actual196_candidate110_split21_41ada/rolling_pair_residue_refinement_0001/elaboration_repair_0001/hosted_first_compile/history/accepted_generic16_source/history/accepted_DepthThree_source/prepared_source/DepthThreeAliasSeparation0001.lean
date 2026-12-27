import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! Formal certificate for the negative chain exposed by the rejected
994 x 493 x 11 product trial. This strengthens the earlier uncompiled
premise-only consumer: only the newly located physical chain is checked.
The positive-word acceptance premise remains explicit. No quotient trace
is asserted to be the physical orbit of 196. -/
namespace Agent104.DFASafety.NativeRefinements.DepthThreeAliasSeparation0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def positiveWord : Word := ⟨[10, 6, 14], some 14⟩
def negativeWord : Word := ⟨[2, 17, 11], some 14⟩
def nextWord : Word := ⟨[5, 15, 4], some 10⟩
def lastWord : Word := ⟨[11, 10, 10], some 0⟩
def badWord : Word := ⟨[2, 3, 2, 1], none⟩
def negativeTail : List Word := [nextWord, lastWord, badWord]

/-- Exactly three new physical transitions and the final forbidden word. -/
theorem new_negative_chain_checked :
    checkBadChain negativeWord negativeTail = true := by
  decide +kernel

/-- Every closed safe DFA rejects the head of this physical chain. -/
theorem negative_head_rejected {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M) :
    ¬ M.accepts negativeWord := by
  exact badChain_rejected M hc hs negativeWord negativeTail
    new_negative_chain_checked

/-- Acceptance of the positive word forces the two prefix states apart. -/
theorem accepted_positive_requires_separation {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (ha : M.accepts positiveWord) :
    M.run M.start [10, 6, 14] ≠ M.run M.start [2, 17, 11] := by
  intro he
  apply negative_head_rejected M hc hs
  change M.final (M.run M.start [2, 17, 11]) (some 14) = true
  change M.final (M.run M.start [10, 6, 14]) (some 14) = true at ha
  rw [← he]
  exact ha

#print axioms new_negative_chain_checked
#print axioms negative_head_rejected
#print axioms accepted_positive_requires_separation
end Agent104.DFASafety.NativeRefinements.DepthThreeAliasSeparation0001

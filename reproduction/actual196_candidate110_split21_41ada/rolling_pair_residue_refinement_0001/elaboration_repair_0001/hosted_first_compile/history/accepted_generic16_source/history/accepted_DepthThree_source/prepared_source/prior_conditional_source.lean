import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! The single alias remaining in the rejected 994 x 493 x 11 product trial.
The genuine positive prefix and the negative head have the same pair sum,
length, alternating charge and two-step predecessor profile. This consumer
uses the saved three-step negative chain as explicit premises. It does not
recompute physical rows or assert that a candidate quotient run is a physical
trajectory. The existing positive-tail theorem is the intended supplier of
positive-prefix acceptance; its current object custody is attached separately. -/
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

/-- The three supplied physical transitions force rejection of the head. -/
theorem negative_head_rejected {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (h0 : Ready negativeWord ∧ stepWord negativeWord = nextWord)
    (h1 : Ready nextWord ∧ stepWord nextWord = lastWord)
    (h2 : Ready lastWord ∧ stepWord lastWord = badWord)
    (hb : Ready badWord ∧ FiniteBad badWord) :
    ¬ M.accepts negativeWord := by
  intro ha
  have ha1 : M.accepts nextWord := by
    rw [← h0.2]
    exact ready_step_accepted M hc h0.1 ha
  have ha2 : M.accepts lastWord := by
    rw [← h1.2]
    exact ready_step_accepted M hc h1.1 ha1
  have ha3 : M.accepts badWord := by
    rw [← h2.2]
    exact ready_step_accepted M hc h2.1 ha2
  exact (ready_bad_rejected M hs hb.1 hb.2) ha3

/-- An accepted positive prefix cannot share the negative head's DFA state. -/
theorem accepted_positive_requires_separation {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (h0 : Ready negativeWord ∧ stepWord negativeWord = nextWord)
    (h1 : Ready nextWord ∧ stepWord nextWord = lastWord)
    (h2 : Ready lastWord ∧ stepWord lastWord = badWord)
    (hb : Ready badWord ∧ FiniteBad badWord)
    (ha : M.accepts positiveWord) :
    M.run M.start [10, 6, 14] ≠ M.run M.start [2, 17, 11] := by
  intro he
  apply negative_head_rejected M hc hs h0 h1 h2 hb
  change M.final (M.run M.start [2, 17, 11]) (some 14) = true
  change M.final (M.run M.start [10, 6, 14]) (some 14) = true at ha
  rw [← he]
  exact ha

#print axioms negative_head_rejected
#print axioms accepted_positive_requires_separation
end Agent104.DFASafety.NativeRefinements.DepthThreeAliasSeparation0001

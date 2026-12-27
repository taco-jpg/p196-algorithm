import P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks

/-! Concrete completion of the two-pair necessary clause.
The two original seed steps and the final negative chain are reused from the
accepted twenty-state certificate. Only the uncatalogued middle physical row
is checked here. No invariant existence or actual seed-to-Bad path is asserted. -/
namespace Agent104.DFASafety.NativeRefinements.UniformBadResidualTwoPairLiteral0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def newInput : Word := ⟨[1, 6, 16], none⟩
def newOutput : Word := ⟨[2, 13, 13], none⟩

private theorem new_physical_row_checked :
    Ready newInput ∧ stepWord newInput = newOutput := by
  decide +kernel

/-- Every original-seed Closed/Safe monitor breaks at least one of these two
specific prefix identifications, at the unchanged none terminal slot. -/
theorem actual196_two_pair_refinement_required
    {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.run M.start [6, 13] ≠ M.run M.start [1, 6, 16] ∨
    M.run M.start [2, 13, 13] ≠ M.run M.start [4, 13] := by
  have hsecond : M.accepts ⟨[6, 13], none⟩ :=
    forwardChain_accepted M hc
      TwentyStateLowerBound.certificate.positiveSeed
      TwentyStateLowerBound.certificate.positiveTail
      TwentyStateLowerBound.positive_transitions_checked
      hseed ⟨[6, 13], none⟩ (by decide +kernel)
  have hrejected : ¬ M.accepts ⟨[4, 13], none⟩ :=
    badChain_rejected M hc hs
      (TwentyStateLowerBound.certificate.negative ⟨149, by decide⟩).initial
      (TwentyStateLowerBound.certificate.negative ⟨149, by decide⟩).tail
      (TwentyStateLowerBound.negative_transitions_checked ⟨149, by decide⟩)
  by_cases he1 : M.run M.start [6, 13] = M.run M.start [1, 6, 16]
  · right
    intro he2
    have halias : M.accepts newInput := by
      change M.final (M.run M.start [1, 6, 16]) none = true
      change M.final (M.run M.start [6, 13]) none = true at hsecond
      rw [← he1]
      exact hsecond
    have hout : M.accepts newOutput := by
      rw [← new_physical_row_checked.2]
      exact ready_step_accepted M hc new_physical_row_checked.1 halias
    apply hrejected
    change M.final (M.run M.start [4, 13]) none = true
    change M.final (M.run M.start [2, 13, 13]) none = true at hout
    rw [← he2]
    exact hout
  · exact Or.inl he1

#print axioms actual196_two_pair_refinement_required
end Agent104.DFASafety.NativeRefinements.UniformBadResidualTwoPairLiteral0001

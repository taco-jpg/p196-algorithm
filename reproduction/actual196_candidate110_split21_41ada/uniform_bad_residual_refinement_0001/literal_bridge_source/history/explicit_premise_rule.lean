import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! The exact two-pair refinement rule extracted from the new 59-state
uniform-residual quotient. Every physical row and the final Bad predicate
remain explicit premises until an accepted literal supplier is bound.
No old physical reduction is repeated, and no actual seed-to-Bad path is claimed. -/
namespace Agent104.DFASafety.NativeRefinements.UniformBadResidualTwoPairRule0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false

def seedWord : Word := ⟨[7], some 18⟩
def firstWord : Word := ⟨[15], some 16⟩
def secondWord : Word := ⟨[6, 13], none⟩
def firstAliasInput : Word := ⟨[1, 6, 16], none⟩
def thirdWord : Word := ⟨[2, 13, 13], none⟩
def secondAliasInput : Word := ⟨[4, 13], none⟩
def badWord : Word := ⟨[9, 7], none⟩

theorem actual196_two_pair_refinement_required_of_physical_rows
    {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts seedWord)
    (h01 : Ready seedWord ∧ stepWord seedWord = firstWord)
    (h12 : Ready firstWord ∧ stepWord firstWord = secondWord)
    (h23 : Ready firstAliasInput ∧ stepWord firstAliasInput = thirdWord)
    (h34 : Ready secondAliasInput ∧ stepWord secondAliasInput = badWord)
    (hbad : Ready badWord ∧ FiniteBad badWord) :
    M.run M.start [6, 13] ≠ M.run M.start [1, 6, 16] ∨
    M.run M.start [2, 13, 13] ≠ M.run M.start [4, 13] := by
  by_cases he1 : M.run M.start [6, 13] = M.run M.start [1, 6, 16]
  · right
    intro he2
    have hfirst : M.accepts firstWord := by
      rw [← h01.2]
      exact ready_step_accepted M hc h01.1 hseed
    have hsecond : M.accepts secondWord := by
      rw [← h12.2]
      exact ready_step_accepted M hc h12.1 hfirst
    have halias1 : M.accepts firstAliasInput := by
      change M.final (M.run M.start [1, 6, 16]) none = true
      change M.final (M.run M.start [6, 13]) none = true at hsecond
      rw [← he1]
      exact hsecond
    have hthird : M.accepts thirdWord := by
      rw [← h23.2]
      exact ready_step_accepted M hc h23.1 halias1
    have halias2 : M.accepts secondAliasInput := by
      change M.final (M.run M.start [4, 13]) none = true
      change M.final (M.run M.start [2, 13, 13]) none = true at hthird
      rw [← he2]
      exact hthird
    have hbadAccepted : M.accepts badWord := by
      rw [← h34.2]
      exact ready_step_accepted M hc h34.1 halias2
    exact ready_bad_rejected M hs hbad.1 hbad.2 hbadAccepted
  · exact Or.inl he1

#print axioms actual196_two_pair_refinement_required_of_physical_rows
end Agent104.DFASafety.NativeRefinements.UniformBadResidualTwoPairRule0001

import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Generic original twenty-state bound, independent of Boolean/Horn extraction. -/
namespace Agent104.DFASafety.TwentyStateLowerBound
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem twenty_states_for_actual196_folded_invariant {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) : 20 ≤ N :=
  checked_certificate_state_lower_bound certificate certificate_checked M hc hs hseed

/-- The previously recovered eleven-state paper bound is subsumed;
it is not claimed as a second new discovery. -/
theorem recovered_eleven_state_bound {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) : 11 ≤ N := by
  have h := twenty_states_for_actual196_folded_invariant M hc hs hseed
  omega

#print axioms twenty_states_for_actual196_folded_invariant
#print axioms recovered_eleven_state_bound
end Agent104.DFASafety.TwentyStateLowerBound

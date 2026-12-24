import P196.FoldedDFAMonitor.Native22ClauseBinding.Composition
import P196.FoldedDFAMonitor.Native22CoreFacts.Negatives
import P196.FoldedDFAMonitor.Native22CoreFacts.PositiveAndPhysical
import P196.FoldedDFAMonitor.Native22CoreFacts.PrefixFacts
import P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NativeAnchorNormalFormN

/-! Supply every selected finite fact from the original invariant hypotheses,
then transfer an arbitrary22-state invariant to the exact selected CNF.
No native solver verdict or refutation premise is used in this assignment. -/
namespace Agent104.DFASafety.Native22ClauseBinding
open Agent107.FoldedDFA
open NativeCNF FinitePrefixCertificate TwentyOneStateLowerBound
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem selected_facts_sound {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩)
    (hlabels : NativeAnchorLabelsN M) :
    FactsSound M coreFacts := by
  refine {
    positive := Native22CoreFacts.selected_positive_words_accepted M hc hseed
    negative := Native22CoreFacts.selected_negative_words_rejected M hc hs
    implications := Native22CoreFacts.selected_physical_edges_respected M hc
    required := Native22CoreFacts.selected_required_prefixes_eq M hlabels
    forbidden := Native22CoreFacts.selected_prefix_exclusions_valid M hc hs hseed hlabels
  }

theorem original_invariant_selectedCore_satisfiable (M : DFA 22)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ assignment : Nat → Bool,
      Std.Sat.CNF.Sat assignment Native22Refutation.selectedCore := by
  obtain ⟨R, hrc, hrs, hrseed, hlabels, _⟩ :=
    exists_native_anchor_normal_formN M hc hs hseed
  exact selectedCore_satisfiable R hrc hrs
    (selected_facts_sound R hrc hrs hrseed hlabels)

#print axioms selected_facts_sound
#print axioms original_invariant_selectedCore_satisfiable
end Agent104.DFASafety.Native22ClauseBinding

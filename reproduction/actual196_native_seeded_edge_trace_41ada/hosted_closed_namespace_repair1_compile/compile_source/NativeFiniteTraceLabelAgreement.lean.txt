import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement

/-!
A finite label certificate for the entire receipted edge-cache trace.

The cache-trace theorem previously required RequestAgreement for every source
and target request. Here each request has a finite certificate checked against
the same supplied final pool and the same supplied label. Exact list matching
prevents a missing certificate, an extra certificate, or a changed trace order
from being silently ignored. Repeated requests and duplicate edges retain their
certificate positions. This sufficient check covers even the keys suppressed
by a cache hit; it does not assert that those keys were looked up at runtime.

One Boolean check now covers the initial numeric cache, native edge admission,
lookup receipts, and all finite label obligations. Its semantic consequence
retains the caller's old Boolean assignment. Actual Python capture, final-pool
authenticity, and old satisfiability remain external premises. No allocator,
new label, replacement assignment, full encoder equivalence, or P196 result
is inferred from this finite successful-call specification.
-/
namespace Agent104.DFASafety.NativeCNF.NativeFiniteTraceLabelAgreement

open Agent107.FoldedDFA
open FinitePrefixCertificate PrefixAcceptanceContinuation EdgeAcceptanceContinuation
open NativeEdgeAdmissionBridge NativeAcceptanceCacheTrace NativeFiniteLabelAgreement

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Rows contain only observed physical keys and positive numeric IDs.
The expected semantic atoms are still computed by checkAcceptanceLabels. -/
structure LabelCertificate where
  source : List ObservedBinding
  target : List ObservedBinding
  deriving DecidableEq, Repr

/-- Exactly one source/target certificate pair per event, in trace order. -/
def checkTraceLabels {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) : List Event → List LabelCertificate → Bool
  | [], [] => true
  | event :: rest, certificate :: certificates =>
      checkAcceptanceLabels pool label event.edge.source.reversedLetters
        event.edge.source.slot certificate.source &&
      (checkAcceptanceLabels pool label event.edge.target.reversedLetters
        event.edge.target.slot certificate.target &&
        checkTraceLabels pool label rest certificates)
  | _, _ => false

/-- Finite checks derive both key-agreement premises for every trace event.
No semantic atom or assignment can be selected by the certificate rows. -/
theorem checked_trace_label_agreement {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (events : List Event) :
    ∀ certificates, checkTraceLabels pool label events certificates = true →
      ∀ event ∈ events,
        RequestAgreement pool label event.edge.source ∧
          RequestAgreement pool label event.edge.target := by
  induction events with
  | nil =>
      intro _certificates _hcheck event hmember
      cases hmember
  | cons event rest ih =>
      intro certificates hcheck
      cases certificates with
      | nil => cases hcheck
      | cons certificate certificates =>
          have hparts :
              checkAcceptanceLabels pool label event.edge.source.reversedLetters
                event.edge.source.slot certificate.source = true ∧
              checkAcceptanceLabels pool label event.edge.target.reversedLetters
                event.edge.target.slot certificate.target = true ∧
              checkTraceLabels pool label rest certificates = true := by
            simpa only [checkTraceLabels, Bool.and_eq_true] using hcheck
          intro actual hmember
          rcases List.mem_cons.mp hmember with hhead | htail
          · subst actual
            exact ⟨checked_acceptance_label_agreement pool label
                event.edge.source.reversedLetters event.edge.source.slot
                certificate.source hparts.1,
              checked_acceptance_label_agreement pool label
                event.edge.target.reversedLetters event.edge.target.slot
                certificate.target hparts.2.1⟩
          · exact ih certificates hparts.2.2 actual htail

/-- All finite premises of the receipted cache-trace endpoint, for one pool
and one label. Native admission and label agreement are separate conjuncts. -/
def checkLabeledCacheTrace {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (cache : NumericCache) (events : List Event)
    (certificates : List LabelCertificate) : Bool :=
  cacheCheck pool cache &&
    (checkReceiptedTrace pool cache events &&
      checkTraceLabels pool label events certificates)

/-- One finite check derives exact ordered deltas, native admission, final
numeric-cache coherence, and satisfaction under the same old assignment. -/
theorem checked_labeled_cache_trace {N : Nat} (M : DFA N)
    (hc : Closed M)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : NumericCache) (events : List Event)
    (certificates : List LabelCertificate)
    (hcheck : checkLabeledCacheTrace pool label cache events certificates = true)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    numericTraceDelta N pool cache events =
      traceDelta N pool (forgetValues cache) (events.map Event.edge) ∧
    checkNativeTrace (forgetValues cache) (events.map Event.edge) = true ∧
    cacheCheck pool (finalNumericCache cache events) = true ∧
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ numericTraceDelta N pool cache events) := by
  have hparts :
      cacheCheck pool cache = true ∧
      checkReceiptedTrace pool cache events = true ∧
      checkTraceLabels pool label events certificates = true := by
    simpa only [checkLabeledCacheTrace, Bool.and_eq_true] using hcheck
  obtain ⟨hdelta, hnative, hfinal⟩ :=
    checked_cache_trace_exact N pool cache events hparts.1 hparts.2.1
  refine ⟨hdelta, hnative, hfinal, ?_⟩
  exact checked_cache_trace_preserves_same_assignment M hc rc x pool label
    cache events hparts.1 hparts.2.1
    (checked_trace_label_agreement pool label events certificates hparts.2.2)
    old hold

end Agent104.DFASafety.NativeCNF.NativeFiniteTraceLabelAgreement

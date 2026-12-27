import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededLearnerTrace
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleFactsCertificate

/-!
UNCOMPILED composition of the constructor, ordered learner trace and finite
sample-fact certificate. Both direct imports still require their actual FULL
acceptance before this module's first compilation.

The same supplied DFA, pool, label, facts and call order are retained. The
sample certificate derives FactsSound; the constructor derives the initial
CNF satisfaction premise. Neither is assumed at the final endpoint.

Closedness, safety and acceptance of the original folded seed remain explicit.
This does not authenticate a Python capture or allocator, prove whole-encoder
correspondence, produce a DFA, or resolve P196.
-/
namespace Agent104.DFASafety.NativeCNF.NativeCertifiedSeededLearnerTrace

open Agent107.FoldedTransducer Agent107.FoldedDFA
open PrefixAcceptanceContinuation EdgeAcceptanceContinuation
open NativeAcceptanceCacheTrace NativeSampleUnitContinuation NativeSeededEdgeTrace
open NativeSeededLearnerTrace

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A finite sample-fact certificate and the existing exact ordered trace check. -/
def checkCertifiedSeededLearnerTrace {N : Nat}
    (facts : Facts)
    (factCertificate : NativeSampleFactsCertificate.Certificate)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (seedCertificate : List NativeFiniteLabelAgreement.ObservedBinding)
    (calls : List LearnerCall) : Bool :=
  NativeSampleFactsCertificate.checkSampleFacts facts factCertificate &&
    checkSeededLearnerTrace facts pool label seedCertificate calls

/-- Constructor plus interleaved sample/edge clauses under the original
assignment, with FactsSound supplied by its finite certificate. -/
theorem checked_certified_seeded_learner_trace {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word))
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (facts : Facts)
    (factCertificate : NativeSampleFactsCertificate.Certificate)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (seedCertificate : List NativeFiniteLabelAgreement.ObservedBinding)
    (calls : List LearnerCall)
    (hcheck : checkCertifiedSeededLearnerTrace facts factCertificate
      pool label seedCertificate calls = true) :
    cacheCheck pool (learnerTraceAfter (initialSampleCache pool) calls).numeric = true ∧
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (Seed196Constructor.constructorCNF M.positive (constructorPool pool) ++
        learnerTraceDelta N pool (initialSampleCache pool) calls) := by
  have hparts :
      NativeSampleFactsCertificate.checkSampleFacts facts factCertificate = true ∧
      checkSeededLearnerTrace facts pool label seedCertificate calls = true := by
    simpa only [checkCertifiedSeededLearnerTrace, Bool.and_eq_true] using hcheck
  have hfacts := NativeSampleFactsCertificate.checked_sample_facts_sound
    M hc hs hseed facts factCertificate hparts.1
  exact checked_seeded_learner_trace M hc hseed rc x facts hfacts
    pool label seedCertificate calls hparts.2

end Agent104.DFASafety.NativeCNF.NativeCertifiedSeededLearnerTrace

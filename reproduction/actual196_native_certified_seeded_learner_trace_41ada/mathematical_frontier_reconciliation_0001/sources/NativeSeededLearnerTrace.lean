import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation

/-!
The seed-196 constructor followed by interleaved successful sample and edge calls.

Both native call families share the same numeric acceptance and implication
caches. This specification threads one SampleCache through their original
order. Edge calls preserve the outer sample caches. The final endpoint derives
initial satisfaction from the existing seed constructor; it has no old-CNF
satisfiability premise and chooses no new pool, label or assignment.

FactsSound, Closed, seed acceptance and finite checks remain explicit.
In particular, native add_positive has no semantic guard and the native
add_negative guard alone is not asserted to supply the positive-time chain
needed by the existing rejection theorem. Actual Python capture, allocator
authenticity, exception traces and full P196 remain outside this statement.
-/
namespace Agent104.DFASafety.NativeCNF.NativeSeededLearnerTrace

open Agent107.FoldedTransducer Agent107.FoldedDFA
open PrefixAcceptanceContinuation EdgeAcceptanceContinuation
open NativeAcceptanceCacheTrace NativeFiniteTraceLabelAgreement
open NativeSampleUnitContinuation NativeSeededEdgeTrace

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

inductive LearnerCall where
  | sample (call : SampleCall)
  | edge (event : Event) (certificate : LabelCertificate)
  deriving DecidableEq, Repr

/-- One shared numeric cache, with outer sample caches retained by edges. -/
def learnerCacheAfter (cache : SampleCache) : LearnerCall → SampleCache
  | .sample call => sampleCacheAfter cache call
  | .edge event _ =>
      { cache with numeric := numericEdgeCacheAfter cache.numeric event }

def learnerCallDelta (N : Nat) (pool : PhysicalKey → Nat)
    (cache : SampleCache) : LearnerCall → Std.Sat.CNF Nat
  | .sample call => sampleDelta N pool cache call
  | .edge event _ => numericEdgeDelta N pool cache.numeric event

def checkLearnerCall {N : Nat} (facts : Facts)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : SampleCache) : LearnerCall → Bool
  | .sample call => checkSampleCall facts pool label cache call
  | .edge event certificate =>
      checkLabeledCacheTrace pool label cache.numeric [event] [certificate]

def learnerTraceAfter (cache : SampleCache) : List LearnerCall → SampleCache
  | [] => cache
  | call :: rest => learnerTraceAfter (learnerCacheAfter cache call) rest

def learnerTraceDelta (N : Nat) (pool : PhysicalKey → Nat)
    (cache : SampleCache) : List LearnerCall → Std.Sat.CNF Nat
  | [] => []
  | call :: rest => learnerCallDelta N pool cache call ++
      learnerTraceDelta N pool (learnerCacheAfter cache call) rest

def checkLearnerCalls {N : Nat} (facts : Facts)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : SampleCache) : List LearnerCall → Bool
  | [] => true
  | call :: rest => checkLearnerCall facts pool label cache call &&
      checkLearnerCalls facts pool label (learnerCacheAfter cache call) rest

def checkLearnerTrace {N : Nat} (facts : Facts)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : SampleCache) (calls : List LearnerCall) : Bool :=
  cacheCheck pool cache.numeric &&
    checkLearnerCalls facts pool label cache calls

/-- Reuse the checked sample or singleton edge endpoint on the same assignment. -/
theorem checked_learner_call_preserves_same_assignment {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (facts : Facts) (hfacts : FactsSound M facts)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : SampleCache) (call : LearnerCall)
    (hcache : cacheCheck pool cache.numeric = true)
    (hcheck : checkLearnerCall facts pool label cache call = true)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    cacheCheck pool (learnerCacheAfter cache call).numeric = true ∧
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ learnerCallDelta N pool cache call) := by
  cases call with
  | sample call =>
      have hcoherent := (checked_sample_call_exact facts pool label
        cache call hcache hcheck).1
      have hsat := checked_sample_preserves_same_assignment M rc x facts hfacts
        pool label cache call hcache hcheck old hold
      exact ⟨hcoherent, hsat⟩
  | edge event certificate =>
      have hstep := checked_labeled_cache_trace M hc rc x pool label
        cache.numeric [event] [certificate] hcheck old hold
      refine ⟨?_, ?_⟩
      · simpa only [learnerCacheAfter, finalNumericCache] using hstep.2.2.1
      · simpa only [learnerCallDelta, numericTraceDelta, List.append_nil]
          using hstep.2.2.2

/-- Ordered interleaving retains one shared cache and the same old assignment. -/
theorem checked_learner_trace_preserves_same_assignment {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (facts : Facts) (hfacts : FactsSound M facts)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : SampleCache) (calls : List LearnerCall)
    (hcache : cacheCheck pool cache.numeric = true)
    (hcheck : checkLearnerCalls facts pool label cache calls = true)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    cacheCheck pool (learnerTraceAfter cache calls).numeric = true ∧
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ learnerTraceDelta N pool cache calls) := by
  induction calls generalizing cache old with
  | nil =>
      refine ⟨hcache, ?_⟩
      simpa only [learnerTraceDelta, List.append_nil] using hold
  | cons call rest ih =>
      have hparts :
          checkLearnerCall facts pool label cache call = true ∧
          checkLearnerCalls facts pool label (learnerCacheAfter cache call) rest = true :=
        Bool.and_eq_true_iff.mp hcheck
      have hstep := checked_learner_call_preserves_same_assignment M hc rc x
        facts hfacts pool label cache call hcache hparts.1 old hold
      have htail := ih (cache := learnerCacheAfter cache call)
        (old := old ++ learnerCallDelta N pool cache call)
        hstep.1 hparts.2 hstep.2
      refine ⟨htail.1, ?_⟩
      simpa only [learnerTraceDelta, List.append_assoc] using htail.2

/-- The constructor has already marked the original seed as positive. -/
def initialSampleCache (pool : PhysicalKey → Nat) : SampleCache :=
  { numeric := initialNumericCache pool
    positives := [seedRequest.key]
    negatives := [] }

def checkSeededLearnerTrace {N : Nat} (facts : Facts)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (seedCertificate : List NativeFiniteLabelAgreement.ObservedBinding)
    (calls : List LearnerCall) : Bool :=
  checkConstructorLabels pool label seedCertificate &&
    checkLearnerTrace facts pool label (initialSampleCache pool) calls

/-- Constructor CNF plus interleaved sample/edge deltas under one assignment.
Initial satisfaction follows from the existing constructor endpoint. -/
theorem checked_seeded_learner_trace {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word))
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (facts : Facts) (hfacts : FactsSound M facts)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (seedCertificate : List NativeFiniteLabelAgreement.ObservedBinding)
    (calls : List LearnerCall)
    (hcheck : checkSeededLearnerTrace facts pool label seedCertificate calls = true) :
    cacheCheck pool (learnerTraceAfter (initialSampleCache pool) calls).numeric = true ∧
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (Seed196Constructor.constructorCNF M.positive (constructorPool pool) ++
        learnerTraceDelta N pool (initialSampleCache pool) calls) := by
  have hparts :
      checkConstructorLabels pool label seedCertificate = true ∧
      checkLearnerTrace facts pool label (initialSampleCache pool) calls = true := by
    simpa only [checkSeededLearnerTrace, Bool.and_eq_true] using hcheck
  have htrace :
      cacheCheck pool (initialSampleCache pool).numeric = true ∧
      checkLearnerCalls facts pool label (initialSampleCache pool) calls = true := by
    simpa only [checkLearnerTrace, Bool.and_eq_true] using hparts.2
  have hconstructor := Seed196Constructor.constructor196_same_assignment
    M rc x hseed (constructorPool pool) label
    (checked_constructor_labels pool label seedCertificate hparts.1)
  exact checked_learner_trace_preserves_same_assignment M hc rc x facts hfacts
    pool label (initialSampleCache pool) calls htrace.1 htrace.2
    (Seed196Constructor.constructorCNF M.positive (constructorPool pool))
    hconstructor

end Agent104.DFASafety.NativeCNF.NativeSeededLearnerTrace

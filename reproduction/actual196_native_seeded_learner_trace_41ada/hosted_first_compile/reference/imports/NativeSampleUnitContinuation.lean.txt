import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement

/-!
The successful positive/negative sample part of the pinned native learner.

An outer positive/negative cache hit returns false and emits nothing. Otherwise
the native method marks that sample cache, completes acceptance (possibly an
acceptance-cache hit), then appends the singleton of its returned identifier,
positive for add_positive and negative for add_negative. These two cache layers
are distinct. All calls below use one supplied full pool, label and assignment.

This finite specification covers successful calls only. It does not authenticate
Python execution, allocator state, raw-word conversion, or entry caches. The
negative integer-chain validation and stored chain values remain external; its
semantic conclusion is supplied through FactsSound for the same DFA. Lists model
set/dictionary membership, not Python insertion order. Exception traces, solver
state, the whole encoder and P196 are not claimed.
-/
namespace Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation

open Agent107.FoldedTransducer Agent107.FoldedDFA
open PrefixAcceptanceContinuation EdgeAcceptanceContinuation
open NativeAcceptanceCacheTrace NativeFiniteLabelAgreement NativeLookupClauseCapture

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The two outer sample caches are separate from the numeric acceptance cache.
Negative chain values are deliberately not represented by this membership model. -/
structure SampleCache where
  numeric : NumericCache
  positives : List WordKey
  negatives : List WordKey
  deriving DecidableEq, Repr

/-- A successful native invocation and its finite evidence. The receipt is the
existing acceptance-call miss ID, not a second getter or a new allocation. -/
structure SampleCall where
  request : Request
  positive : Bool
  receipt : Option Nat
  labels : List ObservedBinding
  deriving DecidableEq, Repr

def recordedSamples (cache : SampleCache) (positive : Bool) : List WordKey :=
  if positive then cache.positives else cache.negatives

def sampleFacts (facts : Facts) (positive : Bool) : List Word :=
  if positive then facts.positive else facts.negative

/-- The Boolean return of a successfully completed add_positive/add_negative.
A false return is the outer duplicate case, before any acceptance call. -/
def sampleAdded (cache : SampleCache) (call : SampleCall) : Bool :=
  decide (call.request.key ∉ recordedSamples cache call.positive)

def markSample (cache : SampleCache) (call : SampleCall) : SampleCache :=
  if call.positive then
    { cache with positives := call.request.key :: cache.positives }
  else
    { cache with negatives := call.request.key :: cache.negatives }

def sampleCacheAfter (cache : SampleCache) (call : SampleCall) : SampleCache :=
  if call.request.key ∈ recordedSamples cache call.positive then cache
  else { markSample cache call with
    numeric := callCacheAfter cache.numeric call.request call.receipt }

/-- Exact clause order: the entire acceptance-call delta, then one unit.
An acceptance-cache hit has an empty first part but still appends the unit. -/
def sampleDelta (N : Nat) (pool : PhysicalKey → Nat)
    (cache : SampleCache) (call : SampleCall) : Std.Sat.CNF Nat :=
  if call.request.key ∈ recordedSamples cache call.positive then []
  else numericCallDelta N pool cache.numeric call.request call.receipt ++
    [[(returnedId cache.numeric call.request call.receipt, call.positive)]]

/-- Check exact absence of evidence for an outer duplicate. For a new sample,
validate the existing cache-call receipt, complete same-label key certificate,
and membership in the appropriate finite semantic sample facts. -/
def checkSampleCall {N : Nat} (facts : Facts) (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (cache : SampleCache) (call : SampleCall) : Bool :=
  if call.request.key ∈ recordedSamples cache call.positive then
    decide (call.receipt = none ∧ call.labels = [])
  else callCheck pool cache.numeric call.request call.receipt &&
    (checkAcceptanceLabels pool label call.request.reversedLetters call.request.slot
      call.labels &&
      decide (call.request.sample.word ∈ sampleFacts facts call.positive))

def sampleTraceAfter (cache : SampleCache) : List SampleCall → SampleCache
  | [] => cache
  | call :: rest => sampleTraceAfter (sampleCacheAfter cache call) rest

def sampleTraceDelta (N : Nat) (pool : PhysicalKey → Nat)
    (cache : SampleCache) : List SampleCall → Std.Sat.CNF Nat
  | [] => []
  | call :: rest => sampleDelta N pool cache call ++
      sampleTraceDelta N pool (sampleCacheAfter cache call) rest

def checkSampleTrace {N : Nat} (facts : Facts) (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (cache : SampleCache) : List SampleCall → Bool
  | [] => true
  | call :: rest => checkSampleCall facts pool label cache call &&
      checkSampleTrace facts pool label (sampleCacheAfter cache call) rest

private theorem checked_new_sample_parts {N : Nat} (facts : Facts)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : SampleCache) (call : SampleCall)
    (hnew : call.request.key ∉ recordedSamples cache call.positive)
    (hcheck : checkSampleCall facts pool label cache call = true) :
    callCheck pool cache.numeric call.request call.receipt = true ∧
    checkAcceptanceLabels pool label call.request.reversedLetters call.request.slot
      call.labels = true ∧
    decide (call.request.sample.word ∈ sampleFacts facts call.positive) = true := by
  have h := hcheck
  simp only [checkSampleCall, hnew, ite_false, Bool.and_eq_true] at h
  exact h

/-- The checked call uses the actual cached/miss return, including on a word
cache hit. Its signed output is exactly acceptance first and the signed unit
last. No positivity premise about the entire pool is introduced. -/
theorem checked_sample_call_exact {N : Nat} (facts : Facts)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : SampleCache) (call : SampleCall)
    (hcache : cacheCheck pool cache.numeric = true)
    (hcheck : checkSampleCall facts pool label cache call = true) :
    cacheCheck pool (sampleCacheAfter cache call).numeric = true ∧
    (call.request.key ∉ recordedSamples cache call.positive →
      0 < returnedId cache.numeric call.request call.receipt ∧
      returnedId cache.numeric call.request call.receipt = acceptanceId pool call.request) ∧
    signedCNF (sampleDelta N pool cache call) =
      (if call.request.key ∈ recordedSamples cache call.positive then []
       else signedCNF (callDelta N pool (forgetValues cache.numeric) call.request) ++
         [[if call.positive then Int.ofNat (acceptanceId pool call.request)
           else -Int.ofNat (acceptanceId pool call.request)]]) := by
  by_cases hseen : call.request.key ∈ recordedSamples cache call.positive
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [sampleCacheAfter, hseen, ite_true] using hcache
    · intro hnew
      exact False.elim (hnew hseen)
    · simp only [sampleDelta, hseen, ite_true, signedCNF, List.map_nil]
  · have hp := checked_new_sample_parts facts pool label cache call hseen hcheck
    have hc := checked_acceptance_cache_call N pool cache.numeric
      call.request call.receipt hcache hp.1
    refine ⟨?_, ?_, ?_⟩
    · simpa only [sampleCacheAfter, hseen, ite_false] using hc.2.1
    · intro _hnew
      exact hc.1
    · simp only [sampleDelta, hseen, ite_false]
      rw [hc.2.2.2, hc.1.2]
      simp only [signedCNF, List.map_append, signedClause, signedLiteral,
        List.map_cons, List.map_nil]

private theorem sample_unit_holds {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (facts : Facts) (hfacts : FactsSound M facts)
    (w : Request) (positive : Bool)
    (hm : w.sample.word ∈ sampleFacts facts positive) :
    Holds M rc x [(Atom.accept w.sample, positive)] := by
  cases positive with
  | false => exact accept_negative M rc x w.sample (hfacts.negative w.sample.word hm)
  | true => exact accept_positive M rc x w.sample (hfacts.positive w.sample.word hm)

private theorem numeric_unit_same_assignment {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (label : Nat → Atom N) (value : Nat) (w : Request) (positive : Bool)
    (hlabel : label value = Atom.accept w.sample)
    (hunit : Holds M rc x [(Atom.accept w.sample, positive)]) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      [[(value, positive)]] := by
  have htyped : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x))
      [[(Atom.accept w.sample, positive)]] := by
    apply cnfHolds_sat
    intro clause hmem
    have heq : clause = [(Atom.accept w.sample, positive)] := List.mem_singleton.mp hmem
    rw [heq]
    exact hunit
  have hrel : Std.Sat.CNF.relabel label ([[ (value, positive) ]] : Std.Sat.CNF Nat) =
      [[(Atom.accept w.sample, positive)]] := by
    simp only [Std.Sat.CNF.relabel, Std.Sat.CNF.Clause.relabel,
      List.map_cons, List.map_nil, hlabel]
  change Std.Sat.CNF.eval (truthAssignment (Meaning M rc x) ∘ label)
    [[(value, positive)]] = true
  rw [← Std.Sat.CNF.eval_relabel label (truthAssignment (Meaning M rc x))
    [[(value, positive)]], hrel]
  exact htyped

private theorem append_sat (assignment : Nat → Bool) (left right : Std.Sat.CNF Nat)
    (hl : Std.Sat.CNF.Sat assignment left) (hr : Std.Sat.CNF.Sat assignment right) :
    Std.Sat.CNF.Sat assignment (left ++ right) := by
  change Std.Sat.CNF.eval assignment left = true at hl
  change Std.Sat.CNF.eval assignment right = true at hr
  change Std.Sat.CNF.eval assignment (left ++ right) = true
  rw [Std.Sat.CNF.eval_append, hl, hr]
  rfl

/-- A successful finite sample-call check preserves the SAME old assignment.
The finite label certificate derives AcceptanceAgreement; FactsSound supplies
only the semantic positive/negative fact used for the returned-ID unit. -/
theorem checked_sample_preserves_same_assignment {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (facts : Facts) (hfacts : FactsSound M facts)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : SampleCache) (call : SampleCall)
    (hcache : cacheCheck pool cache.numeric = true)
    (hcheck : checkSampleCall facts pool label cache call = true)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ sampleDelta N pool cache call) := by
  by_cases hseen : call.request.key ∈ recordedSamples cache call.positive
  · simpa only [sampleDelta, hseen, ite_true, List.append_nil] using hold
  · have hp := checked_new_sample_parts facts pool label cache call hseen hcheck
    have hc := checked_acceptance_cache_call N pool cache.numeric
      call.request call.receipt hcache hp.1
    have hagree := checked_acceptance_label_agreement pool label
      call.request.reversedLetters call.request.slot call.labels hp.2.1
    have hlabel : label (returnedId cache.numeric call.request call.receipt) =
        Atom.accept call.request.sample := by
      rw [hc.1.2]
      exact hagree.acceptance
    have hunit := numeric_unit_same_assignment M rc x label
      (returnedId cache.numeric call.request call.receipt) call.request call.positive
      hlabel (sample_unit_holds M rc x facts hfacts call.request call.positive
        (of_decide_eq_true hp.2.2))
    have hprefix := acceptance_delta_preserves_same_assignment M rc x pool label
      (forgetValues cache.numeric).prefixes (forgetValues cache.numeric).words
      call.request.reversedLetters call.request.slot hagree old hold
    have hcall : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
        (old ++ numericCallDelta N pool cache.numeric call.request call.receipt) := by
      rw [hc.2.2.2]
      exact hprefix
    have hfull := append_sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ numericCallDelta N pool cache.numeric call.request call.receipt)
      [[(returnedId cache.numeric call.request call.receipt, call.positive)]] hcall hunit
    simpa only [sampleDelta, hseen, ite_false, List.append_assoc] using hfull

/-- Ordered sample calls share all caches, the full pool, label and old
assignment. Duplicate outer calls and acceptance-cache hits retain their
distinct semantics throughout the induction. No new witness is chosen. -/
theorem checked_sample_trace_preserves_same_assignment {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (facts : Facts) (hfacts : FactsSound M facts)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : SampleCache) (calls : List SampleCall)
    (hcache : cacheCheck pool cache.numeric = true)
    (hcheck : checkSampleTrace facts pool label cache calls = true)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    cacheCheck pool (sampleTraceAfter cache calls).numeric = true ∧
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ sampleTraceDelta N pool cache calls) := by
  induction calls generalizing cache old with
  | nil =>
      refine ⟨hcache, ?_⟩
      simpa only [sampleTraceDelta, List.append_nil] using hold
  | cons call rest ih =>
      have hp : checkSampleCall facts pool label cache call = true ∧
          checkSampleTrace facts pool label (sampleCacheAfter cache call) rest = true :=
        Bool.and_eq_true_iff.mp hcheck
      have hnext := (checked_sample_call_exact facts pool label cache call hcache hp.1).1
      have hsat := checked_sample_preserves_same_assignment M rc x facts hfacts
        pool label cache call hcache hp.1 old hold
      have htail := ih (cache := sampleCacheAfter cache call)
        (old := old ++ sampleDelta N pool cache call) hnext hp.2 hsat
      refine ⟨htail.1, ?_⟩
      simpa only [sampleTraceDelta, List.append_assoc] using htail.2

end Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation

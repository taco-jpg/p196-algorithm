import P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement

/-!
The original seed-196 constructor followed by the checked numeric edge trace.

The existing constructor statement supplies satisfaction of the initial CNF
under the caller's SAME assignment. The finite constructor check below derives
its key-label premises from all transition keys and the existing finite seed
acceptance check. The two original PhysicalKey types are related by an explicit
tag-preserving map; no identifier, pool entry, label or assignment is selected.

The initial numeric cache records exactly the empty/seed prefix membership,
the seed acceptance value, and the empty implication cache for this fragment.
Cache lists represent membership and stored return values, not Python set or
dictionary iteration order. The final endpoint has no old-CNF satisfiability
premise: that premise is discharged by the existing constructor endpoint.

This fragment includes constructor clauses and checked add_edge calls only.
Actual Python capture, source-bound final-pool authenticity, warmup positive
and negative calls, other encoder families and full-instance correspondence
remain separate. No satisfying closed/safe DFA or P196 conclusion is asserted.
-/
namespace Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace

open Agent107.FoldedTransducer Agent107.FoldedDFA
open PrefixAcceptanceContinuation EdgeAcceptanceContinuation
open NativeEdgeAdmissionBridge NativeAcceptanceCacheTrace NativeFiniteLabelAgreement
open NativeFiniteTraceLabelAgreement

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The original constructor key is read at the identical prefix-call key. -/
def constructorKey : Seed196Constructor.PhysicalKey → PhysicalKey
  | .d a q b => .d a q b
  | .s xs a => .s xs a
  | .e a slot => .e a slot
  | .accept xs center => .accept xs center

def constructorPool (pool : PhysicalKey → Nat) :
    Seed196Constructor.PhysicalKey → Nat :=
  fun key => pool (constructorKey key)

/-- Native ((7,),9), with native terminal slot 10 and Lean center some18. -/
def seedRequest : Request :=
  ⟨[Seed196Constructor.seedLetter], Seed196Constructor.seedSample.slot⟩

private def states (N : Nat) : List (Fin N) :=
  List.ofFn (fun a : Fin N => a)

private theorem mem_states {N : Nat} (a : Fin N) : a ∈ states N :=
  List.mem_ofFn.mpr ⟨a, rfl⟩

/-- Constructor initialization visits every state/letter/target transition.
This finite check reads those same keys from the supplied final pool. -/
def checkTransitionLabels {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) : Bool :=
  (states N).all fun a =>
    (states 19).all fun q =>
      (states N).all fun b =>
        decide (0 < pool (.d a.val q.val b.val) ∧
          label (pool (.d a.val q.val b.val)) = Atom.d a q b)

private theorem checked_transition_labels {N : Nat}
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (hcheck : checkTransitionLabels pool label = true)
    (a : Fin N) (q : Fin 19) (b : Fin N) :
    0 < pool (.d a.val q.val b.val) ∧
      label (pool (.d a.val q.val b.val)) = Atom.d a q b := by
  have ha := List.all_eq_true.mp hcheck a (mem_states a)
  have hq := List.all_eq_true.mp ha q (mem_states q)
  exact of_decide_eq_true (List.all_eq_true.mp hq b (mem_states b))

/-- Transition initialization plus the original finite seed-label checker. -/
def checkConstructorLabels {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (seedCertificate : List ObservedBinding) : Bool :=
  checkTransitionLabels pool label &&
    checkAcceptanceLabels pool label seedRequest.reversedLetters
      seedRequest.slot seedCertificate

/-- Derive the existing constructor agreement on the same physical keys.
The constructor's five obligations are not new theorem hypotheses. -/
theorem checked_constructor_labels {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (seedCertificate : List ObservedBinding)
    (hcheck : checkConstructorLabels pool label seedCertificate = true) :
    Seed196Constructor.PoolLabelAgreement (constructorPool pool) label := by
  have hparts : checkTransitionLabels pool label = true ∧
      checkAcceptanceLabels pool label seedRequest.reversedLetters
        seedRequest.slot seedCertificate = true := by
    simpa only [checkConstructorLabels, Bool.and_eq_true] using hcheck
  have hseed := checked_acceptance_label_agreement pool label
    seedRequest.reversedLetters seedRequest.slot seedCertificate hparts.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a q b
    exact (checked_transition_labels pool label hparts.1 a q b).2
  · intro a
    exact hseed.prefix_keys.1 a
  · intro a
    exact hseed.prefix_keys.2.1 a
  · intro a
    exact hseed.terminal a
  · exact hseed.acceptance

/-- Cache membership and stored numeric return after the seed constructor. -/
def initialNumericCache (pool : PhysicalKey → Nat) : NumericCache :=
  { prefixes := [[7], []]
    words := [(seedRequest.key, acceptanceId pool seedRequest)]
    implications := [] }

def checkSeededEdgeTrace {N : Nat} (pool : PhysicalKey → Nat)
    (label : Nat → Atom N) (seedCertificate : List ObservedBinding)
    (events : List Event) (certificates : List LabelCertificate) : Bool :=
  checkConstructorLabels pool label seedCertificate &&
    checkLabeledCacheTrace pool label (initialNumericCache pool)
      events certificates

/-- The constructor and all ordered edge deltas share one actual assignment.
The starting CNF is the exact existing constructor, not an assumed satisfiable
old list. Original seed acceptance supplies its positive unit obligation. -/
theorem checked_seeded_edge_trace {N : Nat} (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word))
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (seedCertificate : List ObservedBinding)
    (events : List Event) (certificates : List LabelCertificate)
    (hcheck : checkSeededEdgeTrace pool label seedCertificate
      events certificates = true) :
    numericTraceDelta N pool (initialNumericCache pool) events =
      traceDelta N pool (forgetValues (initialNumericCache pool))
        (events.map Event.edge) ∧
    checkNativeTrace (forgetValues (initialNumericCache pool))
      (events.map Event.edge) = true ∧
    cacheCheck pool (finalNumericCache (initialNumericCache pool) events) = true ∧
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (Seed196Constructor.constructorCNF M.positive (constructorPool pool) ++
        numericTraceDelta N pool (initialNumericCache pool) events) := by
  have hparts : checkConstructorLabels pool label seedCertificate = true ∧
      checkLabeledCacheTrace pool label (initialNumericCache pool)
        events certificates = true := by
    simpa only [checkSeededEdgeTrace, Bool.and_eq_true] using hcheck
  have hconstructor := Seed196Constructor.constructor196_same_assignment
    M rc x hseed (constructorPool pool) label
    (checked_constructor_labels pool label seedCertificate hparts.1)
  exact checked_labeled_cache_trace M hc rc x pool label
    (initialNumericCache pool) events certificates hparts.2
    (Seed196Constructor.constructorCNF M.positive (constructorPool pool))
    hconstructor

end Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace

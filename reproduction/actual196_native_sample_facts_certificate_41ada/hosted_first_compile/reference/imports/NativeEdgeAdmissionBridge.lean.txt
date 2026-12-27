import P196.FoldedDFAMonitor.NativeEncodingCompleteness.EdgeAcceptanceContinuation
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSuccessorNormalization

/-!
Literal request conversion and native-successor admission for ordered edge updates.

The source and target native values are built from the exact Edge requests.
Their Word equalities are proved by the terminal-slot definitions, not supplied
as hypotheses.  The finite native check uses validFold and successorFold, and
its soundness reuses the existing normalization and Edge theorems.

This is a mathematical successful-trace specification, not a verified Python
interpreter or a claim about an observed allocator/cache trace.  Applying it
to the native learner still requires the actual canonical arguments, final
pool, cached identifiers, signed literals and successful calls to match the
supplied requests and finite agreement premises.  No assignment is reselected.
The pending dependency modules must pass their own strict and official gates.
-/
namespace Agent104.DFASafety.NativeCNF.NativeEdgeAdmissionBridge

open Agent107.FoldedDFA
open FinitePrefixCertificate PrefixAcceptanceContinuation EdgeAcceptanceContinuation
open Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The native tuple uses ordinary center digits; the Word view doubles once. -/
def requestNative (w : Request) : NativeFold :=
  ⟨letters w.reversedLetters, nativeCenter w.slot⟩

/-- Both input and output requests use this exact representation equality. -/
theorem request_native_word (w : Request) :
    (requestNative w).word = w.sample.word := by
  change Agent107.FoldedTransducer.Word.mk (letters w.reversedLetters)
      ((nativeCenter w.slot).map (fun c => 2 * c)) =
    Agent107.FoldedTransducer.Word.mk (letters w.reversedLetters)
      (NativeVendor.slotCenter w.slot.val)
  by_cases hz : w.slot.val = 0
  · simp only [nativeCenter, NativeVendor.slotCenter, if_pos hz, Option.map]
  · simp only [nativeCenter, NativeVendor.slotCenter, if_neg hz, Option.map]

/-- Validity and the native algorithm's exact output derive the Core admission.
No Ready or stepWord equality is assumed. -/
theorem native_edge_admission (e : Edge)
    (hvalid : validFold (requestNative e.source) = true)
    (hsuccessor : successorFold (requestNative e.source) = requestNative e.target) :
    Ready e.source.sample.word ∧
      stepWord e.source.sample.word = e.target.sample.word := by
  have hready := valid_fold_ready (requestNative e.source) hvalid
  have houtput :
      (successorFold (requestNative e.source)).word =
        (requestNative e.target).word :=
    congrArg NativeFold.word hsuccessor
  have hstep :
      stepWord (requestNative e.source).word = (requestNative e.target).word := by
    rw [← successor_fold_eq_stepWord (requestNative e.source)]
    exact houtput
  constructor
  · simpa only [request_native_word] using hready
  · simpa only [request_native_word] using hstep

/-- A duplicate emits no edge delta, matching the original early return.
A fresh edge is admitted by the literal native normalization specification. -/
def checkNativeEdge (cache : Cache) (e : Edge) : Bool :=
  if e.key ∈ cache.implications then true
  else validFold (requestNative e.source) &&
    decide (successorFold (requestNative e.source) = requestNative e.target)

/-- Later calls see the same prefix, word and implication-cache updates as Edge. -/
def checkNativeTrace (cache : Cache) : List Edge → Bool
  | [] => true
  | e :: es => checkNativeEdge cache e &&
      checkNativeTrace (edgeCacheAfter cache e) es

private theorem check_native_edge_sound (cache : Cache) (e : Edge)
    (hcheck : checkNativeEdge cache e = true) :
    checkEdge cache e = true := by
  by_cases hcached : e.key ∈ cache.implications
  · simp only [checkEdge, hcached, ite_true]
  · have hparts :
        validFold (requestNative e.source) = true ∧
        decide (successorFold (requestNative e.source) = requestNative e.target) = true := by
      simpa only [checkNativeEdge, hcached, ite_false, Bool.and_eq_true] using hcheck
    have hadmission := native_edge_admission e hparts.1 (of_decide_eq_true hparts.2)
    have hready := hadmission.1
    have hstep := hadmission.2
    simp [checkEdge, hcached, hready, hstep]

private theorem check_native_trace_sound (cache : Cache) (events : List Edge)
    (hcheck : checkNativeTrace cache events = true) :
    checkTrace cache events = true := by
  induction events generalizing cache with
  | nil => rfl
  | cons e es ih =>
      have hparts : checkNativeEdge cache e = true ∧
          checkNativeTrace (edgeCacheAfter cache e) es = true := by
        simpa only [checkNativeTrace, Bool.and_eq_true] using hcheck
      have hhead := check_native_edge_sound cache e hparts.1
      have htail := ih (cache := edgeCacheAfter cache e) hparts.2
      simpa only [checkTrace, Bool.and_eq_true] using And.intro hhead htail

/-- The checked native trace preserves the original assignment and old CNF.
Pool and cached-ID correspondence remain explicit finite agreement premises. -/
theorem checked_native_trace_preserves_same_assignment {N : Nat} (M : DFA N)
    (hc : Closed M)
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : Cache) (events : List Edge)
    (hcheck : checkNativeTrace cache events = true)
    (hkeys : ∀ e ∈ events,
      RequestAgreement pool label e.source ∧ RequestAgreement pool label e.target)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ traceDelta N pool cache events) := by
  exact checked_edge_trace_preserves_same_assignment M hc rc x pool label
    cache events (check_native_trace_sound cache events hcheck) hkeys old hold

#print axioms request_native_word
#print axioms native_edge_admission
#print axioms checked_native_trace_preserves_same_assignment

end Agent104.DFASafety.NativeCNF.NativeEdgeAdmissionBridge
